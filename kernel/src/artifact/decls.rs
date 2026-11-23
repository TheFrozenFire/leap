use super::arena::{self, Encoder, Needs, Rows, Table};
use super::manifest::Digest;
use super::wire::{Reader, Row, SELF_SLOT, Writer, index32};
use crate::check::Result;
use crate::env::{Decl, Hints, Identity, Kind, NameKey, Rule};
use crate::parse::Input;
use crate::term::{Expr, NAT_LITERAL_NAMES, Name, Node, STRING_LITERAL_NAMES, Univ};
use rustc_hash::FxHashSet;
use std::sync::Arc;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Group {
    Single,
    Inductive,
    Unsafe,
    Partial,
}

impl Group {
    fn of(kind: &Kind, unsafe_: bool, partial: bool) -> Self {
        match kind {
            Kind::Inductive { .. } => Self::Inductive,
            Kind::Definition { .. } if unsafe_ => Self::Unsafe,
            Kind::Definition { .. } if partial => Self::Partial,
            _ => Self::Single,
        }
    }

    fn read(reader: &mut Reader<'_>) -> Result<Self> {
        match reader.byte()? {
            0 => Ok(Self::Single),
            1 => Ok(Self::Inductive),
            2 => Ok(Self::Unsafe),
            3 => Ok(Self::Partial),
            _ => Err("invalid kernel artifact declaration block".into()),
        }
    }
}

pub(super) fn write_block(
    input: &Input,
    names: &[Name],
    address: &Digest,
    encoder: &mut Encoder<'_>,
    directory: &mut Writer,
    payload: &mut Writer,
) -> Result<()> {
    let first = input.env.get(names[0])?;
    directory.byte(Group::of(&first.kind, first.unsafe_, first.partial) as u8);
    directory.count(names.len())?;
    directory.bytes.extend_from_slice(address);
    for &name in names {
        let decl = input.env.get(name)?;
        let display = input.committed_display_name(name);
        directory.row(encoder.name(display)?);
        let parent = match input.env.name_key(name) {
            NameKey::Str(parent, _) | NameKey::Num(parent, _) => names
                .iter()
                .take_while(|&&n| n != name)
                .position(|n| n == parent),
            NameKey::Root => None,
        };
        directory.flag(parent.is_some());
        if let Some(parent) = parent {
            directory.u32(index32(parent)?);
        }
        directory.count(decl.params.len())?;
        write_decl(encoder, payload, decl)?;
    }
    Ok(())
}

fn write_names(
    writer: &mut Writer,
    list: &[Name],
    encoder: &mut Encoder<'_>,
    declarations: bool,
) -> Result<()> {
    writer.count(list.len())?;
    for &name in list {
        let row = if declarations {
            encoder.declaration(name)?
        } else {
            encoder.name(name)?
        };
        writer.row(row);
    }
    Ok(())
}

pub(super) fn write_decl(
    encoder: &mut Encoder<'_>,
    writer: &mut Writer,
    decl: &Decl,
) -> Result<()> {
    writer.flag(decl.unsafe_);
    writer.flag(decl.partial);
    write_names(writer, &decl.params, encoder, false)?;
    writer.row(encoder.term(decl.ty)?);
    match &decl.kind {
        Kind::Axiom => writer.byte(0),
        Kind::Definition { value, hints } => {
            writer.byte(1);
            writer.row(encoder.term(*value)?);
            match hints {
                Hints::Opaque => writer.byte(0),
                Hints::Abbrev => writer.byte(1),
                Hints::Regular(priority) => {
                    writer.byte(2);
                    writer.u32(*priority);
                }
            }
        }
        Kind::Opaque => writer.byte(2),
        Kind::Inductive {
            params,
            indices,
            ctors,
            recursive,
            reflexive,
            nested,
            all,
            result,
            index,
        } => {
            writer.byte(3);
            writer.count(*params)?;
            writer.count(*indices)?;
            write_names(writer, ctors, encoder, true)?;
            writer.flag(*recursive);
            writer.flag(*reflexive);
            writer.count(*nested)?;
            write_names(writer, all, encoder, true)?;
            writer.row(encoder.level(*result)?);
            writer.row(encoder.level(*index)?);
        }
        Kind::Constructor {
            induct,
            params,
            fields,
        } => {
            writer.byte(4);
            writer.row(encoder.declaration(*induct)?);
            writer.count(*params)?;
            writer.count(*fields)?;
        }
        Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            k,
            induct,
        } => {
            writer.byte(5);
            writer.count(*params)?;
            writer.count(*indices)?;
            writer.count(*motives)?;
            writer.count(*minors)?;
            writer.flag(*k);
            writer.row(encoder.declaration(*induct)?);
            writer.count(rules.len())?;
            for rule in rules {
                writer.row(encoder.declaration(rule.ctor)?);
                writer.count(rule.nfields)?;
                writer.row(encoder.term(rule.rhs)?);
            }
        }
        Kind::Quot(kind) => {
            writer.byte(6);
            writer.blob(kind.as_bytes())?;
        }
    }
    match decl.identity.as_deref() {
        None => writer.byte(0),
        Some(Identity::Body {
            value,
            theorem: false,
        }) => {
            writer.byte(1);
            writer.row(encoder.term(*value)?);
        }
        Some(Identity::Theorem { fingerprint }) => {
            writer.byte(2);
            writer.bytes.extend_from_slice(&fingerprint.to_le_bytes());
        }
        Some(Identity::Body { theorem: true, .. }) => {
            return Err("theorem is missing its structural fingerprint".into());
        }
        Some(Identity::Inductive {
            params,
            indices,
            ctors,
            all,
            nested,
            recursive,
            reflexive,
            unsafe_,
        }) => {
            writer.byte(3);
            writer.count(*params)?;
            writer.count(*indices)?;
            write_names(writer, ctors, encoder, true)?;
            write_names(writer, all, encoder, true)?;
            writer.count(*nested)?;
            writer.flag(*recursive);
            writer.flag(*reflexive);
            writer.flag(*unsafe_);
        }
        Some(Identity::Constructor {
            induct,
            params,
            fields,
            unsafe_,
        }) => {
            writer.byte(4);
            writer.row(encoder.declaration(*induct)?);
            writer.count(*params)?;
            writer.count(*fields)?;
            writer.flag(*unsafe_);
        }
    }
    Ok(())
}

pub(super) struct Directory {
    groups: Vec<Group>,
    sizes: Vec<usize>,
    pub(super) blocks: Vec<u32>,
    pub(super) arities: Vec<usize>,
    pub(super) addresses: Vec<(Digest, u32)>,
    display: Vec<Name>,
}

pub(super) fn read_directory(
    input: &mut Input,
    reader: &mut Reader<'_>,
    imported: &[&Rows],
    rows: &mut Rows,
) -> Result<Directory> {
    let count = reader.count(37)?;
    let mut directory = Directory {
        groups: Vec::new(),
        sizes: Vec::new(),
        blocks: Vec::new(),
        arities: Vec::new(),
        addresses: Vec::new(),
        display: Vec::new(),
    };
    let mut reserved = rustc_hash::FxHashSet::default();
    for block in 1..=count {
        let group = Group::read(reader)?;
        let size = reader.count(13)?;
        if size == 0 || (group == Group::Single && size != 1) {
            return Err("incorrect kernel artifact block size".into());
        }
        let address: Digest = reader
            .bytes(32)?
            .try_into()
            .map_err(|_| "invalid kernel artifact block address")?;
        directory.groups.push(group);
        directory.sizes.push(size);
        let start = rows.declarations.len();
        for index in 0..size {
            let display = arena::resolve(reader.row()?, rows, imported, Table::Names)?;
            if display == 0 || input.artifact_has_copy_component(display) {
                return Err("invalid kernel artifact display name".into());
            }
            index32(input.env.names.len())?;
            let name = if reader.flag()? {
                let parent = reader.u32()? as usize;
                if parent >= index {
                    return Err("kernel artifact name parent must precede its child".into());
                }
                let actual_parent = rows.declarations[start + parent];
                let display_parent = directory.display[start + parent];
                match input.env.name_key(display).clone() {
                    NameKey::Str(prefix, suffix) if prefix == display_parent => {
                        input.env.str_name(actual_parent, &suffix)
                    }
                    NameKey::Num(prefix, suffix) if prefix == display_parent => {
                        input.env.num_name(actual_parent, suffix)
                    }
                    _ => {
                        return Err(
                            "kernel artifact generated name does not extend its parent".into()
                        );
                    }
                }
            } else {
                input.declaration_name(display)
            };
            if input.env.decls.contains_key(&name) || !reserved.insert(name) {
                return Err("duplicate kernel artifact declaration".into());
            }
            rows.declarations.push(name);
            directory.display.push(display);
            directory.blocks.push(index32(block)?);
            directory.arities.push(reader.u32()? as usize);
            directory.addresses.push((address, index32(index)?));
        }
    }
    Ok(directory)
}

struct BlockReader<'a> {
    imported: &'a [&'a Rows],
    rows: &'a Rows,
    needs: &'a [Needs],
    directory: &'a Directory,
    block: u32,
}

impl BlockReader<'_> {
    fn decl(&self, row: Row, local_block: bool) -> Result<Name> {
        let name = arena::resolve(row, self.rows, self.imported, Table::Declarations)?;
        if row.slot == SELF_SLOT {
            let scope = self.block - u32::from(!local_block);
            if self.directory.blocks[row.index as usize] > scope {
                return Err("kernel artifact declaration uses a later block".into());
            }
        }
        Ok(name)
    }

    fn term(&self, input: &Input, row: Row, local_block: bool) -> Result<Expr> {
        let expr = arena::resolve(row, self.rows, self.imported, Table::Terms)?;
        if row.slot == SELF_SLOT {
            let need = self.needs[row.index as usize];
            let scope = self.block - u32::from(!local_block);
            if need.block > scope {
                return Err("kernel artifact term uses a later declaration block".into());
            }
            if need.nat {
                self.literal_support(input, &NAT_LITERAL_NAMES)?;
            }
            if need.string {
                self.literal_support(input, &STRING_LITERAL_NAMES)?;
            }
        }
        let metadata = input.t.meta[expr as usize];
        if metadata.free != 0 || metadata.loose() != 0 {
            return Err("kernel artifact declaration contains an unbound variable".into());
        }
        Ok(expr)
    }

    fn literal_support(&self, input: &Input, names: &[&str]) -> Result<()> {
        for name in names {
            let id = input
                .env
                .name_map
                .get(*name)
                .copied()
                .ok_or("missing kernel artifact literal support")?;
            input.get_dependency(id)?;
        }
        Ok(())
    }

    fn names(&self, reader: &mut Reader<'_>, declarations: bool) -> Result<Vec<Name>> {
        let count = reader.count(8)?;
        let mut names = Vec::new();
        for _ in 0..count {
            let row = reader.row()?;
            names.push(if declarations {
                self.decl(row, true)?
            } else {
                arena::resolve(row, self.rows, self.imported, Table::Names)?
            });
        }
        Ok(names)
    }

    fn declaration(
        &self,
        input: &Input,
        reader: &mut Reader<'_>,
        group: Group,
        index: usize,
    ) -> Result<Decl> {
        let unsafe_ = reader.flag()?;
        let partial = reader.flag()?;
        if unsafe_ && partial {
            return Err("invalid kernel artifact safety flags".into());
        }
        let params = self.names(reader, false)?;
        if params.len() != self.directory.arities[index] || super::super::has_duplicates(&params) {
            return Err("invalid kernel artifact universe parameters".into());
        }
        let ty_ref = reader.row()?;
        let tag = reader.byte()?;
        let ty = self.term(
            input,
            ty_ref,
            matches!(tag, 4 | 5) && group == Group::Inductive,
        )?;
        let kind = match tag {
            0 => Kind::Axiom,
            1 => {
                let value = self.term(input, reader.row()?, unsafe_ || partial)?;
                let hints = match reader.byte()? {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    2 => Hints::Regular(reader.u32()?),
                    _ => return Err("invalid kernel artifact reducibility hint".into()),
                };
                Kind::Definition { value, hints }
            }
            2 => Kind::Opaque,
            3 => Kind::Inductive {
                params: reader.u32()? as usize,
                indices: reader.u32()? as usize,
                ctors: self.names(reader, true)?,
                recursive: reader.flag()?,
                reflexive: reader.flag()?,
                nested: reader.u32()? as usize,
                all: self.names(reader, true)?,
                result: arena::resolve(reader.row()?, self.rows, self.imported, Table::Levels)?,
                index: arena::resolve(reader.row()?, self.rows, self.imported, Table::Levels)?,
            },
            4 => Kind::Constructor {
                induct: self.decl(reader.row()?, true)?,
                params: reader.u32()? as usize,
                fields: reader.u32()? as usize,
            },
            5 => {
                let params = reader.u32()? as usize;
                let indices = reader.u32()? as usize;
                let motives = reader.u32()? as usize;
                let minors = reader.u32()? as usize;
                let k = reader.flag()?;
                let induct = self.decl(reader.row()?, true)?;
                let count = reader.count(20)?;
                let mut rules = Vec::new();
                for _ in 0..count {
                    let ctor = self.decl(reader.row()?, true)?;
                    let nfields = reader.u32()? as usize;
                    let rhs = self.term(input, reader.row()?, true)?;
                    rules.push(Rule { ctor, nfields, rhs });
                }
                Kind::Recursor {
                    params,
                    indices,
                    motives,
                    minors,
                    rules,
                    k,
                    induct,
                }
            }
            6 => {
                let kind = reader.text()?;
                if !matches!(kind, "type" | "ctor" | "lift" | "ind") {
                    return Err("invalid kernel artifact quotient kind".into());
                }
                Kind::Quot(kind.into())
            }
            _ => return Err("invalid kernel artifact declaration kind".into()),
        };
        let identity = match reader.byte()? {
            0 => None,
            1 => Some(Identity::Body {
                value: self.term(input, reader.row()?, false)?,
                theorem: false,
            }),
            2 => {
                let bytes = reader
                    .bytes(16)?
                    .try_into()
                    .map_err(|_| "invalid kernel artifact theorem fingerprint")?;
                Some(Identity::Theorem {
                    fingerprint: u128::from_le_bytes(bytes),
                })
            }
            3 => Some(Identity::Inductive {
                params: reader.u32()? as usize,
                indices: reader.u32()? as usize,
                ctors: self.names(reader, true)?,
                all: self.names(reader, true)?,
                nested: reader.u32()? as usize,
                recursive: reader.flag()?,
                reflexive: reader.flag()?,
                unsafe_: reader.flag()?,
            }),
            4 => Some(Identity::Constructor {
                induct: self.decl(reader.row()?, true)?,
                params: reader.u32()? as usize,
                fields: reader.u32()? as usize,
                unsafe_: reader.flag()?,
            }),
            _ => return Err("invalid kernel artifact declaration identity".into()),
        };
        let allowed = match (&kind, identity.as_ref()) {
            (Kind::Axiom, None) => group == Group::Single && !partial,
            (Kind::Definition { .. }, None) => group == Group::of(&kind, unsafe_, partial),
            (Kind::Opaque, Some(Identity::Body { .. })) => group == Group::Single && !partial,
            (Kind::Opaque, Some(Identity::Theorem { .. })) => {
                group == Group::Single && !partial && !unsafe_
            }
            (Kind::Inductive { .. }, Some(Identity::Inductive { .. })) => {
                group == Group::Inductive && !partial
            }
            (Kind::Constructor { .. }, None | Some(Identity::Constructor { .. })) => {
                group == Group::Inductive && !partial
            }
            (Kind::Recursor { .. }, None) => group == Group::Inductive && !partial,
            (Kind::Quot(_), None) => group == Group::Single && !partial && !unsafe_,
            _ => false,
        };
        if !allowed {
            return Err("kernel artifact declaration doesn't match its block or identity".into());
        }
        if !valid_universes(input, &params, ty, &kind, identity.as_ref()) {
            return Err("kernel artifact declaration contains a foreign universe parameter".into());
        }
        Ok(Decl {
            name: self.rows.declarations[index],
            params,
            ty,
            kind,
            unsafe_,
            partial,
            identity: identity.map(Arc::new),
        })
    }
}

fn valid_universes(
    input: &Input,
    params: &[Name],
    ty: Expr,
    kind: &Kind,
    identity: Option<&Identity>,
) -> bool {
    let mut terms = vec![ty];
    let mut levels = Vec::new();
    match kind {
        Kind::Definition { value, .. } => terms.push(*value),
        Kind::Recursor { rules, .. } => {
            for rule in rules {
                terms.push(rule.rhs);
            }
        }
        Kind::Inductive { result, index, .. } => levels.extend_from_slice(&[*result, *index]),
        _ => {}
    }
    if let Some(Identity::Body { value, .. }) = identity {
        terms.push(*value);
    }
    let mut visited = FxHashSet::default();
    while let Some(expr) = terms.pop() {
        if !input.t.meta[expr as usize].polymorphic || !visited.insert(expr) {
            continue;
        }
        match &input.t.nodes[expr as usize] {
            Node::Sort(level) => levels.push(*level),
            Node::Const(_, universes) => levels.extend_from_slice(universes.as_slice()),
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                terms.extend_from_slice(&[*a, *b])
            }
            Node::Let(a, b, c) => terms.extend_from_slice(&[*a, *b, *c]),
            Node::Proj(_, _, child) => terms.push(*child),
            _ => {}
        }
    }
    let mut allowed = FxHashSet::default();
    for &param in params {
        allowed.insert(param);
    }
    visited.clear();
    while let Some(level) = levels.pop() {
        if !visited.insert(level) {
            continue;
        }
        match input.t.u.levels[level as usize] {
            Univ::Param(name) if !allowed.contains(&name) => return false,
            Univ::Succ(child) => levels.push(child),
            Univ::Max(a, b) | Univ::IMax(a, b) => levels.extend_from_slice(&[a, b]),
            _ => {}
        }
    }
    true
}

pub(super) fn read_blocks(
    input: &mut Input,
    reader: &mut Reader<'_>,
    imported: &[&Rows],
    rows: &Rows,
    directory: &Directory,
    needs: &[Needs],
) -> Result<()> {
    let mut index = 0;
    for block in 0..directory.groups.len() {
        let group = directory.groups[block];
        let size = directory.sizes[block];
        let scope = BlockReader {
            imported,
            rows,
            needs,
            directory,
            block: index32(block + 1)?,
        };
        let mut declarations = Vec::new();
        for _ in 0..size {
            declarations.push(scope.declaration(
                input,
                reader,
                group,
                index + declarations.len(),
            )?);
        }
        if group == Group::Inductive && !matches!(declarations[0].kind, Kind::Inductive { .. }) {
            return Err("kernel artifact inductive block does not start with a former".into());
        }
        if group == Group::Inductive {
            validate_inductive_links(input, &declarations)?;
        }
        input.count = input
            .count
            .checked_add(if group == Group::Inductive { 1 } else { size })
            .ok_or("kernel artifact declaration count overflow")?;
        for decl in declarations {
            let name = decl.name;
            input.env.insert(decl)?;
            input.register_artifact_declaration(name, directory.display[index]);
            index += 1;
        }
    }
    Ok(())
}

fn validate_inductive_links(input: &Input, declarations: &[Decl]) -> Result<()> {
    use rustc_hash::FxHashMap;

    let mut local = FxHashMap::default();
    let mut listed_constructors = FxHashSet::default();
    let mut former_count = 0;
    for declaration in declarations {
        local.insert(declaration.name, &declaration.kind);
        if let Kind::Inductive { ctors, .. } = &declaration.kind {
            former_count += 1;
            for &ctor in ctors {
                listed_constructors.insert(ctor);
            }
        }
    }
    for declaration in declarations {
        match &declaration.kind {
            Kind::Inductive { all, ctors, .. } => {
                if all.len() != former_count
                    || super::super::has_duplicates(all)
                    || super::super::has_duplicates(ctors)
                {
                    return Err("invalid kernel artifact inductive family".into());
                }
                for former in all {
                    if !matches!(local.get(former), Some(Kind::Inductive { .. })) {
                        return Err("kernel artifact family member is not a local former".into());
                    }
                }
                for constructor in ctors {
                    if !matches!(local.get(constructor), Some(Kind::Constructor { induct, .. }) if *induct == declaration.name)
                    {
                        return Err("kernel artifact constructor belongs to another former".into());
                    }
                }
            }
            Kind::Constructor { induct, params, .. } => {
                if !listed_constructors.contains(&declaration.name)
                    || !matches!(local.get(induct), Some(Kind::Inductive { params: former_params, .. })
                        if former_params == params)
                {
                    return Err("kernel artifact constructor has no matching former".into());
                }
            }
            Kind::Recursor { induct, rules, .. } => {
                let former = local
                    .get(induct)
                    .copied()
                    .or_else(|| input.get_dependency(*induct).ok().map(|decl| &decl.kind));
                if !matches!(former, Some(Kind::Inductive { .. })) {
                    return Err("kernel artifact recursor has no inductive former".into());
                }
                for rule in rules {
                    let constructor = local
                        .get(&rule.ctor)
                        .copied()
                        .or_else(|| input.get_dependency(rule.ctor).ok().map(|decl| &decl.kind));
                    if !matches!(constructor, Some(Kind::Constructor { induct: parent, .. }) if parent == induct)
                    {
                        return Err(
                            "kernel artifact recursor rule has no matching constructor".into()
                        );
                    }
                }
            }
            _ => return Err("invalid member of kernel artifact inductive block".into()),
        }
    }
    Ok(())
}
