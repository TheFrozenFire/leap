module

public import Proof.Spec.Records

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

universe u

/-- Constant occurrence includes type annotations, projection structure names, and the complete constructor expansion of literals, including the smaller literals occurring in those expansions. -/
inductive ExprUses : ConLeche.Expr → ConLeche.Name → Prop
  | const {n us} : ExprUses (.const n us) n
  | fvar {i ty n} : ExprUses ty n → ExprUses (.fvar i ty) n
  | appLeft {f a n} : ExprUses f n → ExprUses (.app f a) n
  | appRight {f a n} : ExprUses a n → ExprUses (.app f a) n
  | lamType {a b n} : ExprUses a n → ExprUses (.lam a b) n
  | lamBody {a b n} : ExprUses b n → ExprUses (.lam a b) n
  | piType {a b n} : ExprUses a n → ExprUses (.forallE a b) n
  | piBody {a b n} : ExprUses b n → ExprUses (.forallE a b) n
  | letType {a v b n} : ExprUses a n → ExprUses (.letE a v b) n
  | letValue {a v b n} : ExprUses v n → ExprUses (.letE a v b) n
  | letBody {a v b n} : ExprUses b n → ExprUses (.letE a v b) n
  | projName {s i a} : ExprUses (.proj s i a) s
  | projArg {s i a n} : ExprUses a n → ExprUses (.proj s i a) n
  | nat {k n} : ExprUses (ConLeche.natLitToConstructor k) n → ExprUses (.lit (.natVal k)) n
  | str {s n} : ExprUses (ConLeche.strLitToConstructor s) n → ExprUses (.lit (.strVal s)) n

/-- The literal dependency qualification includes even the empty string's constructor wrapper. -/
theorem string_literal_uses_ofList (s : String) :
    ExprUses (.lit (.strVal s)) ConLeche.stringOfListName :=
  .str (.appLeft .const)

/-- Dependencies carried by installed kinds, including internally generated recursor rhs terms and the whole mutual inductive package. Quotient installation validates primitive equality; its lift/ind computation rules refer to the quotient constructor. -/
inductive KindUses (t : term.Terms) (e : env.Environment) : env.Kind → ConLeche.Name → Prop
  | definition {v h expr n} : ExprReads t e noLocals v expr → ExprUses expr n →
      KindUses t e (.Definition v h) n
  | inductiveMember {np ni cs recursive reflexive nested all id n} : id ∈ all.val ++ cs.val → CNameReads e id n →
      KindUses t e (.Inductive np ni cs recursive reflexive nested all) n
  | constructorParent {p np nf n} : CNameReads e p n → KindUses t e (.Constructor p np nf) n
  | recursorParent {np ni nm minors rules k p n} : CNameReads e p n →
      KindUses t e (.Recursor np ni nm minors rules k p) n
  | recursorCtor {np ni nm minors rules k p r n} : r ∈ rules.val → CNameReads e r.ctor n →
      KindUses t e (.Recursor np ni nm minors rules k p) n
  | recursorRhs {np ni nm minors rules k p r expr n} : r ∈ rules.val →
      ExprReads t e noLocals r.rhs expr → ExprUses expr n →
      KindUses t e (.Recursor np ni nm minors rules k p) n
  | quotientEq {kind} : KindUses t e (.Quot kind) ConLeche.eqName
  | quotientRule {kind} : kind = "lift" ∨ kind = "ind" →
      KindUses t e (.Quot kind) (ConLeche.Name.ofLeanName ``Quot.mk)

/-- Mathematical dependencies of installed and original declaration kinds, including all recursor right-hand sides and mutual package members. -/
def SourceKindUses : SourceKind → ConLeche.Name → Prop
  | .inductiveK _ _ ctors _ _ _, n => n ∈ ctors
  | .constructorK parent _ _ _, n => n = parent
  | .recursorK _ _ _ _ rules _ parent, n => parent = some n ∨ ∃ r ∈ rules, n = r.ctor ∨ ExprUses r.rhs n
  | .quotient kind, n => n = ConLeche.eqName ∨
      ((kind = "lift" ∨ kind = "ind") ∧ n = ConLeche.Name.ofLeanName ``Quot.mk)
  | _, _ => False

/-- Mutual package members are dependencies of inductive types and recursors. Plain declaration `all` lists are source metadata and are not read by checking or evaluation. -/
def SourceGroupUses (d : SourceDecl) (n : ConLeche.Name) : Prop :=
  match d.kind with
  | .inductiveK .. | .recursorK .. => n ∈ d.all
  | _ => False

/-- A declaration depends on its original type, optional original value, mutual inductive package and kind metadata. -/
def SourceDeclUses (d : SourceDecl) (n : ConLeche.Name) : Prop :=
  ExprUses d.type n ∨ (∃ v, d.value = some v ∧ ExprUses v n) ∨ SourceGroupUses d n ∨ SourceKindUses d.kind n

/-- An installed declaration retains its complete mathematical metadata as well as its denotation image. -/
structure InstalledDecl where
  declaration : SourceDecl
  image : ConLeche.ConstantInfo

/-- A ghost installation event: the original record and its source position, the boundary before installation, and every installed or generated declaration with all its rules. -/
structure HistoryEntry where
  source : LocatedEvent
  installationBoundary : Nat
  installed : List InstalledDecl

/-- Ordered ghost declaration history, with bodies captured before jobs or scratch storage are discarded. -/
abbrev DeclHistory := List HistoryEntry

/-- Source preservation identifies every history entry with the complete record-order interpretation, including all bodies and original inductive packages. -/
def SourcePreserved (bytes : List Std.U8) (history : DeclHistory) : Prop :=
  RecordsRead bytes (history.map HistoryEntry.source) ∧
    ∀ records, RecordsRead bytes records → records = history.map HistoryEntry.source

/-- All original declarations of a history, in source order and original package order. -/
def DeclHistory.originals (history : DeclHistory) : List SourceDecl :=
  history.flatMap (fun entry => entry.source.event.declarations)

/-- All installed and generated declarations, grouped by their installation boundary. -/
def DeclHistory.installed (history : DeclHistory) : List InstalledDecl := history.flatMap HistoryEntry.installed

/-- A structural name actually installed by the ghost history. -/
def Installed (history : DeclHistory) (n : ConLeche.Name) : Prop :=
  ∃ d ∈ history.installed, d.declaration.name = n

/-- Direct dependency uses both original source syntax and complete installed/generated syntax, including package cycles. -/
def DirectDependency (history : DeclHistory) (n m : ConLeche.Name) : Prop :=
  (∃ d ∈ history.originals, d.name = n ∧ SourceDeclUses d m) ∨
  (∃ d ∈ history.installed, d.declaration.name = n ∧ SourceDeclUses d.declaration m)

/-- Reflexive transitive dependency, so an unapproved axiom also excludes itself. -/
inductive DependsOn (history : DeclHistory) : ConLeche.Name → ConLeche.Name → Prop
  | refl {n} : DependsOn history n n
  | step {n m k} : DirectDependency history n m → DependsOn history m k → DependsOn history n k

/-- The three axioms whose interpretations the semantic construction may supply. -/
def ApprovedAxiom (n : ConLeche.Name) : Prop :=
  n = ConLeche.Name.ofLeanName ``propext ∨ n = ConLeche.Name.ofLeanName ``Classical.choice ∨
    n = ConLeche.Name.ofLeanName ``Quot.sound

/-- An installed actual axiom with an unapproved structural name; theorem opacity and quotient primitives are distinct kinds. -/
def ForbiddenAxiom (history : DeclHistory) (n : ConLeche.Name) : Prop :=
  ∃ d ∈ history.installed, d.declaration.name = n ∧ d.declaration.kind = .axiomK ∧ ¬ ApprovedAxiom n

/-- Every axiom in a declaration's dependency cone has an approved name.
This qualification permits excluded axioms with reserved literal names. -/
def ApprovedDependencies (history : DeclHistory) (n : ConLeche.Name) : Prop :=
  ∀ m, DependsOn history n m → ¬ ForbiddenAxiom history m

/-- An unsafe or partial installed entry, independently of its name or kind. -/
def Flagged (history : DeclHistory) (n : ConLeche.Name) : Prop :=
  ∃ d ∈ history.installed, d.declaration.name = n ∧ d.declaration.Flagged

/-- Excluded leaves include unapproved axioms and every unsafe or partial entry, including entries with approved axiom names. -/
def Excluded (history : DeclHistory) (n : ConLeche.Name) : Prop :=
  ForbiddenAxiom history n ∨ Flagged history n

/-- Clean installed constants have no dependency through source or installed syntax on an unapproved axiom or an unsafe/partial entry. -/
def Clean (history : DeclHistory) (n : ConLeche.Name) : Prop :=
  Installed history n ∧ ∀ m, DependsOn history n m → ¬ Excluded history m

/-- Absence of excluded leaves makes every installed declaration clean. -/
theorem clean_of_no_excluded {history n} (hn : Installed history n)
    (h : ∀ m, ¬ Excluded history m) : Clean history n := ⟨hn, fun m _ => h m⟩

/-- Without forbidden axioms, a declaration is clean exactly when its dependency cone avoids flagged entries. -/
theorem clean_of_axiom_free {history n} (hn : Installed history n)
    (h : ∀ m, ¬ ForbiddenAxiom history m)
    (safe : ∀ m, DependsOn history n m → ¬ Flagged history m) : Clean history n := by
  refine ⟨hn, fun m path bad => ?_⟩
  exact bad.elim (h m) (safe m path)

/-- A history without axioms or flagged entries has every installed declaration clean. -/
theorem clean_of_no_axioms {history n} (hn : Installed history n)
    (h : ∀ d ∈ history.installed, d.declaration.kind ≠ .axiomK)
    (safe : ∀ d ∈ history.installed, d.declaration.Safe) : Clean history n := by
  apply clean_of_axiom_free hn
  · rintro m ⟨d, hd, _, hk, _⟩
    exact h d hd hk
  · rintro m _ ⟨d, hd, _, bad⟩
    exact (safe d hd).not_flagged bad

/-- Dependency paths concatenate. -/
theorem DependsOn.trans {history n m k} (h : DependsOn history n m)
    (h' : DependsOn history m k) : DependsOn history n k := by
  induction h with
  | refl => exact h'
  | step hd _ ih => exact .step hd (ih h')

/-- An installed dependency of a clean constant is clean. -/
theorem Clean.dependency {history n m} (h : Clean history n) (hm : Installed history m)
    (hd : DependsOn history n m) : Clean history m := ⟨hm, fun k hk => h.2 k (hd.trans hk)⟩

/-- An unapproved installed axiom cannot be clean. -/
theorem forbidden_not_clean {history n} (h : ForbiddenAxiom history n) : ¬ Clean history n :=
  fun hc => hc.2 n .refl (.inl h)

/-- Flagged entries cannot be clean, even at an approved structural name. -/
theorem flagged_not_clean {history n} (h : Flagged history n) : ¬ Clean history n :=
  fun hc => hc.2 n .refl (.inr h)

/-- Universe syntax agrees when every natural universe assignment gives the same level. -/
def LevelsAgree (u v : ConLeche.Level) : Prop :=
  ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v

/-- Original expression syntax agrees with arena syntax up to universe normalization; expression constructors, indices and structural names are preserved. -/
inductive SyntaxAgrees : ConLeche.Expr → ConLeche.Expr → Prop
  | bvar (i) : SyntaxAgrees (.bvar i) (.bvar i)
  | sort {u v} : LevelsAgree u v → SyntaxAgrees (.sort u) (.sort v)
  | const {n us vs} : List.Forall₂ LevelsAgree us vs → SyntaxAgrees (.const n us) (.const n vs)
  | app {a b a' b'} : SyntaxAgrees a a' → SyntaxAgrees b b' → SyntaxAgrees (.app a b) (.app a' b')
  | lam {a b a' b'} : SyntaxAgrees a a' → SyntaxAgrees b b' → SyntaxAgrees (.lam a b) (.lam a' b')
  | pi {a b a' b'} : SyntaxAgrees a a' → SyntaxAgrees b b' → SyntaxAgrees (.forallE a b) (.forallE a' b')
  | letE {a v b a' v' b'} : SyntaxAgrees a a' → SyntaxAgrees v v' → SyntaxAgrees b b' →
      SyntaxAgrees (.letE a v b) (.letE a' v' b')
  | proj {n i a b} : SyntaxAgrees a b → SyntaxAgrees (.proj n i a) (.proj n i b)
  | lit (l) : SyntaxAgrees (.lit l) (.lit l)

/-- An empty-universe constant retains exactly its syntax under universe normalization. -/
theorem SyntaxAgrees.const_nil {n e} (h : SyntaxAgrees (.const n []) e) : e = .const n [] := by
  cases h with | const hs => cases hs; rfl

/-- Export indices resolve to a mathematical natural using the shared BigUint model. -/
inductive IndexValue : ingest.Index → Nat → Prop
  | small {n} : IndexValue (.Small n) n.val
  | big {b n} : NatReads b n → U64.max < n → IndexValue (.Big b) n

/-- A mathematical export index has a unique generated representation. -/
theorem IndexValue.injective {left right number} (a : IndexValue left number)
    (b : IndexValue right number) : left = right := by
  generalize same : number = other at b
  cases a <;> cases b
  · congr 1
    apply UScalar.eq_of_val_eq
    assumption
  · have bound : (‹U64›).val ≤ U64.max := by scalar_tac
    omega
  · have bound : (‹U64›).val ≤ U64.max := by scalar_tac
    omega
  · congr 1
    apply num_bigint.biguint.BigUint.ext
    dsimp only [NatReads] at *
    omega

/-- An index is present in the generated sparse/dense map with its actual arena handle. -/
def IndexResolves (map : parse.IndexMap) (n : Nat) (id : Std.U32) : Prop :=
  ∃ ix, IndexValue ix n ∧ parse.IndexMap.get map ix = ok (some id)

/-- Every mathematical table entry has a generated binding, and every generated binding reads as its source entry at its actual handle. Expression and universe normalization preserve mathematical meaning. -/
structure RecordTablesRead (i : parse.Input) (tables : RecordTables) : Prop where
  names : ∀ index n, tables.names index = some n ↔
    ∃ id, IndexResolves i.names index id ∧ CNameReads i.env id n
  levels : ∀ index u, tables.levels index = some u →
    ∃ id v, IndexResolves i.levels index id ∧ LevelReads i.env.name_keys i.t.u.levels id v ∧ LevelsAgree u v
  exprs : ∀ index expr, tables.exprs index = some expr →
    ∃ id value, IndexResolves i.exprs index id ∧ ExprReads i.t i.env noLocals id value ∧ SyntaxAgrees expr value
  levelCoverage : ∀ index id, IndexResolves i.levels index id →
    ∃ u v, tables.levels index = some u ∧ LevelReads i.env.name_keys i.t.u.levels id v ∧ LevelsAgree u v
  exprCoverage : ∀ index id, IndexResolves i.exprs index id →
    ∃ expr value, tables.exprs index = some expr ∧ ExprReads i.t i.env noLocals id value ∧ SyntaxAgrees expr value
  nameCoverage : ∀ index id, IndexResolves i.names index id →
    ∃ n, tables.names index = some n ∧ CNameReads i.env id n

/-- A borrowed or owned Rust string has its actual decoded mathematical string. -/
def CowStringReads (cow : alloc.borrow.Cow Str String) (text : String) : Prop :=
  match cow with
  | .Borrowed bytes => StrReads bytes text
  | .Owned value => value = text

mutual
/-- A generated JSON subtree has this complete mathematical value. -/
inductive JsonValueReads : json.Value → RecordJson → Prop
  | null {v} : json.Value.item v = ok .Null → JsonValueReads v .null
  | bool {v b} : json.Value.as_bool v = ok (.Ok b) → JsonValueReads v (.bool b)
  | number {v start stop text} : json.Value.item v = ok (.Number start stop) →
      String.fromUTF8? ((strBytes v.text).extract start.val stop.val) = some text →
      JsonNumber text.toList → JsonValueReads v (.number text)
  | string {v cow text} : json.Value.as_str v = ok (.Ok cow) → CowStringReads cow text →
      JsonValueReads v (.string text)
  | array {v first len js} : json.Value.item v = ok (.Array first len) → js.length = len.val →
      JsonArrayReads v first.val js → JsonValueReads v (.array js)
  | object {v first len fs} : json.Value.item v = ok (.Object first len) → fs.length = len.val →
      JsonObjectReads v first.val fs → JsonValueReads v (.object fs)
/-- Every array link is read in order. -/
inductive JsonArrayReads : json.Value → Nat → List RecordJson → Prop
  | nil {v first} : JsonArrayReads v first []
  | cons {v first id j js} : v.doc.links.val[first]? = some id →
      JsonValueReads { v with index := id } j → JsonArrayReads v (first + 1) js →
      JsonArrayReads v first (j :: js)
/-- Every object key/value link pair is read in order. -/
inductive JsonObjectReads : json.Value → Nat → List (String × RecordJson) → Prop
  | nil {v first} : JsonObjectReads v first []
  | cons {v first key value k j fields} :
      v.doc.links.val[first]? = some key → v.doc.links.val[first + 1]? = some value →
      JsonValueReads { v with index := key } (.string k) →
      JsonValueReads { v with index := value } j → JsonObjectReads v (first + 2) fields →
      JsonObjectReads v first ((k,j) :: fields)
end

/-- A generated package installer receives exactly this original source event, interpreted using the export-index maps at its installation boundary. -/
def PackageInputReads (before : parse.Input) (raw : json.Value) (tag : String) (event : SourceEvent) : Prop :=
  ∃ j tables, JsonValueReads raw j ∧ RecordTablesRead before tables ∧ readSourceEvent tables tag j = some event

/-- Every installed recursor rule retains its constructor, field count and mathematical right-hand side. -/
def SourceRuleReads (t : term.Terms) (e : env.Environment) (r : env.Rule) (source : SourceRule) : Prop :=
  CNameReads e r.ctor source.ctor ∧ r.nfields.val = source.nfields ∧
    ∃ rhs, ExprReads t e noLocals r.rhs rhs ∧ SyntaxAgrees source.rhs rhs

/-- Stored declaration kinds retain all dependency-bearing names, bodies and generated rules; original theorem and opaque bodies are kept by the source event. -/
inductive SourceKindReads (t : term.Terms) (e : env.Environment) : env.Kind → SourceKind → Prop
  | axiomK : SourceKindReads t e .Axiom .axiomK
  | opaqueK : SourceKindReads t e .Opaque .opaqueK
  | theoremK : SourceKindReads t e .Opaque .theoremK
  | definition {id hint safety} :
      SourceKindReads t e (.Definition id hint) (.definition (hintsRead hint) safety)
  | inductiveK {np ni cs recursive storedReflexive storedNested all names ctors nested reflexive} :
      List.Forall₂ (CNameReads e) all.val names → List.Forall₂ (CNameReads e) cs.val ctors →
      SourceKindReads t e (.Inductive np ni cs recursive storedReflexive storedNested all)
        (.inductiveK np.val ni.val ctors nested recursive reflexive)
  | constructorK {parent np nf n index} : CNameReads e parent n →
      SourceKindReads t e (.Constructor parent np nf) (.constructorK n index np.val nf.val)
  | recursorK {np ni nm minors rules k parent n rs} : CNameReads e parent n →
      List.Forall₂ (SourceRuleReads t e) rules.val rs →
      SourceKindReads t e (.Recursor np ni nm minors rules k parent)
        (.recursorK np.val ni.val nm.val minors.val rs k (some n))
  | quotient {kind} : SourceKindReads t e (.Quot kind) (.quotient kind)

/-- A source signature and optional original body read in the snapshot where its job is captured. -/
def JobReads (t : term.Terms) (e : env.Environment) (job : parse.Job) (source : SourceDecl) : Prop :=
  CNameReads e job.decl.name source.name ∧
  List.Forall₂ (CNameReads e) job.decl.params.val source.params ∧
  (∃ ty, ExprReads t e noLocals job.decl.ty ty ∧ SyntaxAgrees source.type ty) ∧
  (match job.value, source.value with
   | none, none => True
   | some id, some value => ∃ v, ExprReads t e noLocals id v ∧ SyntaxAgrees value v
   | _, _ => False) ∧
  job.theorem = (match source.kind with | .theoremK => true | _ => false) ∧
  SourceKindReads t e job.decl.kind source.kind ∧
  job.decl.unsafe_ = false ∧ job.decl.partial = false ∧ source.isUnsafe = false ∧
  (match job.decl.kind with | .Definition id _ => job.value = some id | _ => True) ∧ source.Safe

/-- Successful checking evidence for an original plain declaration, retaining the exact job/body association and the checker's snapshot. -/
structure JobChecked (source : SourceDecl) where
  terms : term.Terms
  environment : env.Environment
  store : nbe.Store
  job : parse.Job
  resultTerms : term.Terms
  resultStore : nbe.Store
  reading : JobReads terms environment job source
  checked : parse.check_job terms environment store job = ok (resultTerms, resultStore, .Ok ())

/-- The stored declaration has this complete mathematical kind, type, parameters and body, with its precise denotation image. -/
def DeclarationMatches (t : term.Terms) (e : env.Environment) (d : env.Decl) (installed : InstalledDecl) : Prop :=
  DeclReads t e d installed.image ∧ CNameReads e d.name installed.declaration.name ∧
    installed.image.name = installed.declaration.name ∧
    installed.image.toConstantVal.levelParams = installed.declaration.params ∧
    SyntaxAgrees installed.declaration.type installed.image.toConstantVal.type ∧
    SourceKindReads t e d.kind installed.declaration.kind ∧
    (match d.kind with
     | .Definition id _ => ∃ value expr, installed.declaration.value = some value ∧
         ExprReads t e noLocals id expr ∧ SyntaxAgrees value expr
     | _ => installed.declaration.value = none) ∧
    (d.kind = .Axiom ↔ installed.declaration.kind = .axiomK) ∧
    (match d.kind with
     | .Inductive _ _ _ _ _ _ all => List.Forall₂ (CNameReads e) all.val installed.declaration.all
     | _ => installed.declaration.all = []) ∧
    d.unsafe_ = installed.declaration.unsafeFlag ∧ d.partial = installed.declaration.partialFlag

/-- Each final installed declaration has its exact stored association. -/
def InstalledDeclReads (i : parse.Input) (installed : InstalledDecl) : Prop :=
  ∃ id d, lookupDecl i.env id = ok (some d) ∧ d.name = id ∧ DeclarationMatches i.t i.env d installed

/-- A checking or installation snapshot contains exactly the declarations of this history prefix, with complete mathematical metadata and no extraneous constants. -/
def HistorySnapshot (history : DeclHistory) (t : term.Terms) (e : env.Environment) : Prop :=
  (∀ installed ∈ history.installed, ∃ id d,
    lookupDecl e id = ok (some d) ∧ d.name = id ∧ DeclarationMatches t e d installed) ∧
  (∀ id d, lookupDecl e id = ok (some d) → d.name = id ∧
    ∃ installed ∈ history.installed, DeclarationMatches t e d installed)

/-- Original kinds survive installation; supplied recursors acquire their actual parent name when their package is installed. -/
inductive SourceKindInstalled : SourceKind → SourceKind → Prop
  | same (kind) : SourceKindInstalled kind kind
  | recursor {np ni nm minors rules k parent} :
      SourceKindInstalled (.recursorK np ni nm minors rules k none)
        (.recursorK np ni nm minors rules k (some parent))

/-- A runtime constant-use guard with its declaration reading. Flag agreement relates the checked lookup to every retained history entry at that structural name; it is supplied by snapshot coverage, name uniqueness and declaration persistence. -/
structure GuardedUse (history : DeclHistory) (constantName : ConLeche.Name) where
  present : Installed history constantName
  engine : nbe.Engine
  handle : U32
  levels : nbe.List
  after : nbe.Engine
  decl : env.Decl
  view : nbe.View
  viewCall : nbe.Engine.view engine = ok view
  named : CNameReads view.env handle constantName
  lookup : nbe.View.decl view handle = ok (.Ok decl)
  checked : nbe.Engine.check_constant engine handle levels = ok (.Ok (), after)
  flags : ∀ entry ∈ history.installed, entry.declaration.name = constantName →
    decl.unsafe_ = entry.declaration.unsafeFlag ∧ decl.partial = entry.declaration.partialFlag

/-- Every dependency of a safe installed name with approved axiom dependencies
has successful constant-use safety evidence. Intrinsic literal and package
dependencies use the installer's canonical package certificates. -/
def HistoryUseGuards (history : DeclHistory) : Prop :=
  ∀ n, Installed history n → ¬ Flagged history n → ApprovedDependencies history n → ∀ m,
    DirectDependency history n m → Nonempty (GuardedUse history m)

/-- Exact final installed coverage and source association: no installed declaration is omitted or invented, names are unique, boundaries count all preceding installed declarations, and every original declaration survives with its name, parameters and type. -/
structure HistoryInstalled (history : DeclHistory) (finalState : parse.Input) : Prop where
  representation : ∃ image, InstallerInvariant finalState.t finalState.env image
  boundaries : ∀ idx entry, history[idx]? = some entry →
    entry.installationBoundary = ((history.take idx).flatMap HistoryEntry.installed).length
  positions : ∀ (a b : Nat) (ea eb : HistoryEntry), history[a]? = some ea → history[b]? = some eb → a < b →
    ea.source.position < eb.source.position
  unique : (history.installed.map (fun d => d.declaration.name)).Nodup
  reading : ∀ d ∈ history.installed, InstalledDeclReads finalState d
  coverage : ∀ id d, lookupDecl finalState.env id = ok (some d) →
    ∃ installed ∈ history.installed, DeclarationMatches finalState.t finalState.env d installed
  sources : ∀ entry ∈ history, ∀ d ∈ entry.source.event.declarations,
    ∃ installed ∈ entry.installed, installed.declaration.name = d.name ∧
      installed.declaration.params = d.params ∧ installed.declaration.type = d.type ∧
      SourceKindInstalled d.kind installed.declaration.kind ∧
      (match d.kind with | .definition _ _ => installed.declaration.value = d.value | _ => True) ∧
      installed.declaration.unsafeFlag = d.unsafeFlag ∧
      installed.declaration.partialFlag = d.partialFlag
  plain : ∀ entry ∈ history, ∀ d, entry.source.event = .constant d → entry.installed.length = 1
  axioms : ∀ installed ∈ history.installed, installed.declaration.kind = .axiomK →
    ∃ source ∈ history.originals, source.name = installed.declaration.name ∧ source.kind = .axiomK
  dependencyOrder : ∀ (idx : Nat) (entry : HistoryEntry), history[idx]? = some entry →
    ∀ source ∈ entry.source.event.declarations, ∀ nm,
      (ExprUses source.type nm ∨ (∃ value, source.value = some value ∧ ExprUses value nm) ∨
        SourceKindUses source.kind nm) →
      Installed (history.take idx) nm ∨
        (∃ types ctors recs, entry.source.event = .inductiveK types ctors recs ∧ Installed [entry] nm) ∨
        (source.Flagged ∧ (∃ hint safety, source.kind = .definition hint safety) ∧
          nm = source.name ∧ Installed [entry] nm)
  useGuards : HistoryUseGuards history
  kindDependencies : ∀ id d n, lookupDecl finalState.env id = ok (some d) →
    KindUses finalState.t finalState.env d.kind n →
    ∃ installed ∈ history.installed, CNameReads finalState.env d.name installed.declaration.name ∧
      SourceDeclUses installed.declaration n

/-- Acceptance is the successful generated `new`/`read` path. `read` includes `flush`, hence `submit` and `finish`; the trusted contracts in `Kernel.Shell` give its lines and worker checks sequential meaning. `ok (.Err _, _)`, panic and divergence are not acceptance. The length bound is the domain of the shell's input contract. `size` is the driver's optional allocation hint. -/
def Accepts {T : Type u} (R : alloc.io.read.Read T) (input : T) (bytes : List Std.U8)
    (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner)
    (size : Option Std.U64) (finalState : parse.Input) : Prop :=
  Shell.Reads R input bytes ∧ bytes.length ≤ Usize.max ∧
    ∃ initial, parse.Input.new threads = ok initial ∧
      parse.Input.read R initial input size = ok (.Ok (), finalState)

/-- A plain source entry retains its resolved signature, original body and safety tags at the input boundary. -/
def PlainInputReads (before : parse.Input) (decl : env.Decl) (value : Option U32)
    (theoremFlag : Bool) (source : SourceDecl) : Prop :=
  CNameReads before.env decl.name source.name ∧
  List.Forall₂ (CNameReads before.env) decl.params.val source.params ∧
  (∃ ty, ExprReads before.t before.env noLocals decl.ty ty ∧ SyntaxAgrees source.type ty) ∧
  (match value, source.value with
   | none, none => True
   | some id, some body => ∃ actual, ExprReads before.t before.env noLocals id actual ∧ SyntaxAgrees body actual
   | _, _ => False) ∧
  SourceKindReads before.t before.env decl.kind source.kind ∧
  theoremFlag = (match source.kind with | .theoremK => true | _ => false) ∧
  decl.unsafe_ = source.unsafeFlag ∧ decl.partial = source.partialFlag

/-- A flagged plain entry is structurally checked and installed by the actual shared declaration path, without a typing certificate. Its snapshots retain the precise before/after prefix and its queue is unchanged. -/
structure UninterpretedInstalled (priorHistory : DeclHistory) (entry : HistoryEntry) (source : SourceDecl) where
  before : parse.Input
  after : parse.Input
  decl : env.Decl
  value : Option U32
  theoremFlag : Bool
  reading : PlainInputReads before decl value theoremFlag source
  flagged : source.Flagged
  signature : parse.Input.check_uninterpreted_expr before decl.ty (alloc.vec.Vec.deref decl.params) none = ok (.Ok ())
  body : ∀ id, value = some id → parse.Input.check_uninterpreted_expr before id
    (alloc.vec.Vec.deref decl.params)
    (match decl.kind with | .Definition .. => some decl.name | _ => none) = ok (.Ok ())
  installed : parse.Input.declaration before decl value theoremFlag = ok (.Ok (), after)
  queue : after.jobs = before.jobs
  inputSnapshot : HistorySnapshot priorHistory before.t before.env
  outputSnapshot : HistorySnapshot (priorHistory ++ [entry]) after.t after.env

/-- Safe plain entries retain actual typing certificates. Flagged plain entries retain structural installation evidence. Package checks keep their synchronous generated executions. -/
def HistoryChecked (history : DeclHistory) : Prop := by
  classical
  exact
    ∀ (idx : Nat) (entry : HistoryEntry), history[idx]? = some entry → match entry.source.event with
    | .constant d => match d.kind with
      | .quotient _ => ∃ before raw after,
          HistorySnapshot (history.take idx) before.t before.env ∧
          PackageInputReads before raw "quot" entry.source.event ∧
          quotient.add before raw = ok (.Ok (), after) ∧
          HistorySnapshot (history.take (idx + 1)) after.t after.env
      | _ => if d.Flagged then Nonempty (UninterpretedInstalled (history.take idx) entry d)
        else ∃ checked : JobChecked d, ∃ boundary,
          idx < boundary ∧ boundary ≤ history.length ∧
          HistorySnapshot (history.take boundary) checked.terms checked.environment
    | .inductiveK _ _ _ => ∃ before raw after,
        HistorySnapshot (history.take idx) before.t before.env ∧
        PackageInputReads before raw "inductive" entry.source.event ∧
        inductive.add before raw = ok (.Ok (), after) ∧
        HistorySnapshot (history.take (idx + 1)) after.t after.env

/-- An exact accepted history carries final installed coverage, checking evidence and an actual generated replay from `new`, with the same complete source history. The replay retains a reachable generated execution; standalone job witnesses do not by themselves certify reachable cache contents. -/
def AcceptedHistory (history : DeclHistory) (finalState : parse.Input) : Prop :=
  HistoryInstalled history finalState ∧ HistoryChecked history ∧
    ∃ (T : Type u) (R : alloc.io.read.Read T), ∃ input bytes threads size,
      Accepts R input bytes threads size finalState ∧ SourcePreserved bytes history

/-- Source-preserving byte refinement determines the entire original record history, not just a selectable subset of dependencies. -/
theorem SourcePreserved.determines {bytes a b} (ha : SourcePreserved bytes a) (hb : SourcePreserved bytes b) :
    a.map HistoryEntry.source = b.map HistoryEntry.source := (ha.2 _ hb.1).symm

/-- An original proof value creates a dependency even if the installed theorem's value is erased. -/
theorem original_value_dependency {history d n} (hd : d ∈ history.originals) {value}
    (hv : d.value = some value) (hu : ExprUses value n) : DependsOn history d.name n :=
  .step (.inl ⟨d, hd, rfl, .inr (.inl ⟨value, hv, hu⟩)⟩) .refl

/-- A dependency occurring solely in an erased original proof body still prevents cleanliness. -/
theorem erased_proof_not_clean {history d n value} (hd : d ∈ history.originals)
    (hv : d.value = some value) (hu : ExprUses value n) (bad : ForbiddenAxiom history n) :
    ¬ Clean history d.name := fun clean => clean.2 n (original_value_dependency hd hv hu) (.inl bad)

/-- A nonempty axiom-free mathematical history can have clean installed constants; cleanliness is not empty by definition. -/
theorem clean_history_nonempty : ∃ history : DeclHistory, ∃ n, Clean history n := by
  let source : SourceDecl := ⟨ConLeche.falseName, .inductiveK 0 0 [] 0 false false,
    [], .sort .zero, none, [ConLeche.falseName], false⟩
  let installed : InstalledDecl := ⟨source,
    .indInfo ⟨ConLeche.falseName, [], .sort .zero⟩ { all := [ConLeche.falseName] }⟩
  let entry : HistoryEntry := ⟨⟨2, .inductiveK [source] [] []⟩, 0, [installed]⟩
  refine ⟨[entry], ConLeche.falseName, clean_of_no_axioms ?_ ?_ ?_⟩
  · exact ⟨installed, by simp [DeclHistory.installed, entry], rfl⟩
  · intro d hd
    simp only [DeclHistory.installed, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      entry, List.mem_singleton] at hd
    subst d
    simp [installed, source]
  · intro d hd
    simp only [DeclHistory.installed, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      entry, List.mem_singleton] at hd
    subst d
    simp [installed, source, SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag]

end
end Kernel.Proof.Spec
