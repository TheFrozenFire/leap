module

public import Proof.Spec.Read
public import Lean.Data.Json.Parser

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

/-- Constant occurrence includes type annotations, projection structure names, and the complete
constructor expansion of literals, including the smaller literals occurring in those expansions. -/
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

/-- The NDJSON bytes, with successful UTF-8 decoding required. -/
def bytesArray (bytes : List Std.U8) : ByteArray :=
  ⟨(bytes.map fun b => UInt8.ofNat b.val).toArray⟩

/-- A source declaration record in the exporter's NDJSON shape. Each line is parsed separately;
malformed surrounding lines do not create declaration records. -/
def SourceRecord (bytes : List Std.U8) (tag : String) (record : Lean.Json) : Prop :=
  ∃ text line json, String.fromUTF8? (bytesArray bytes) = some text ∧
    line ∈ text.splitOn "\n" ∧ Lean.Json.parse line = .ok json ∧ json.getObjVal? tag = .ok record

/-- The two representations of an arbitrary export index. -/
inductive IndexValue : ingest.Index → Nat → Prop
  | small {n} : IndexValue (.Small n) n.val
  | big {b n} : NatReads b n → IndexValue (.Big b) n

/-- An export index is resolved with the generated index map, including its sparse entries. -/
def IndexResolves (map : parse.IndexMap) (n : Nat) (id : Std.U32) : Prop :=
  ∃ ix, IndexValue ix n ∧ parse.IndexMap.get map ix = ok (some id)

/-- The source retains proof values that `Kind.Opaque` erases. Resolution uses the final export
index maps, whose append-only interpretation is an obligation of the parser refinement. -/
def SourceValue (bytes : List Std.U8) (i : parse.Input) (n : ConLeche.Name)
    (value : ConLeche.Expr) : Prop :=
  ∃ tag record ni vi nh vh,
    tag ∈ (["def", "opaque", "thm"] : List String) ∧ SourceRecord bytes tag record ∧
    record.getObjValAs? Nat "name" = .ok ni ∧ record.getObjValAs? Nat "value" = .ok vi ∧
    IndexResolves i.names ni nh ∧ IndexResolves i.exprs vi vh ∧
    CNameReads i.env nh n ∧ ExprReads i.t i.env noLocals vh value

/-- Dependencies carried by installed kinds, including internally generated recursor rhs terms
and the whole mutual inductive package. Quotient installation validates primitive equality;
its lift/ind computation rules refer to the quotient constructor. -/
inductive KindUses (t : term.Terms) (e : env.Environment) : env.Kind → ConLeche.Name → Prop
  | definition {v h expr n} : ExprReads t e noLocals v expr → ExprUses expr n →
      KindUses t e (.Definition v h) n
  | inductiveMember {np ni cs recursive all id n} : id ∈ all.val ++ cs.val → CNameReads e id n →
      KindUses t e (.Inductive np ni cs recursive all) n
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

/-- A stored name with its actual declaration. -/
def Installed (i : parse.Input) (n : ConLeche.Name) : Prop :=
  ∃ id d, lookupDecl i.env id = ok (some d) ∧ d.name = id ∧ CNameReads i.env id n

/-- A declaration's type, retained value, erased source value, and installed rules all contribute
edges. Reserved declarations are treated by their installed kinds and signatures, not exempted. -/
def DirectDependency (bytes : List Std.U8) (i : parse.Input) (n m : ConLeche.Name) : Prop :=
  ∃ id d, lookupDecl i.env id = ok (some d) ∧ CNameReads i.env d.name n ∧
    ((∃ ty, ExprReads i.t i.env noLocals d.ty ty ∧ ExprUses ty m) ∨
      KindUses i.t i.env d.kind m ∨ (∃ value, SourceValue bytes i n value ∧ ExprUses value m))

/-- Reflexive transitive dependency, so a forbidden axiom also excludes itself. -/
inductive DependsOn (bytes : List Std.U8) (i : parse.Input) : ConLeche.Name → ConLeche.Name → Prop
  | refl {n} : DependsOn bytes i n n
  | step {n m k} : DirectDependency bytes i n m → DependsOn bytes i m k → DependsOn bytes i n k

/-- The only axioms whose interpretations the semantic construction may supply. -/
def ApprovedAxiom (n : ConLeche.Name) : Prop :=
  n = ConLeche.Name.ofLeanName ``propext ∨ n = ConLeche.Name.ofLeanName ``Classical.choice ∨
    n = ConLeche.Name.ofLeanName ``Quot.sound

/-- An actual installed `Kind.Axiom`, rather than an opaque theorem or a quotient primitive. -/
def ForbiddenAxiom (i : parse.Input) (n : ConLeche.Name) : Prop :=
  ∃ id d, lookupDecl i.env id = ok (some d) ∧ d.kind = .Axiom ∧
    CNameReads i.env d.name n ∧ ¬ ApprovedAxiom n

/-- Clean constants have no dependency, through types, values, literal expansions or installed
rules and transitively through other declarations, on an unapproved axiom. -/
def Clean (bytes : List Std.U8) (i : parse.Input) (n : ConLeche.Name) : Prop :=
  Installed i n ∧ ∀ m, DependsOn bytes i n m → ¬ ForbiddenAxiom i m

theorem clean_of_axiom_free {bytes i n} (hn : Installed i n)
    (h : ∀ m, ¬ ForbiddenAxiom i m) : Clean bytes i n :=
  ⟨hn, fun m _ => h m⟩

theorem clean_of_no_axioms {bytes i n} (hn : Installed i n)
    (h : ∀ id d, lookupDecl i.env id = ok (some d) → d.kind ≠ .Axiom) : Clean bytes i n := by
  apply clean_of_axiom_free hn
  rintro m ⟨id, d, hd, hk, _, _⟩
  exact h id d hd hk

theorem DependsOn.trans {bytes i n m k} (h : DependsOn bytes i n m)
    (h' : DependsOn bytes i m k) : DependsOn bytes i n k := by
  induction h with
  | refl => exact h'
  | step hd _ ih => exact .step hd (ih h')

theorem Clean.dependency {bytes i n m} (h : Clean bytes i n) (hm : Installed i m)
    (hd : DependsOn bytes i n m) : Clean bytes i m :=
  ⟨hm, fun k hk => h.2 k (hd.trans hk)⟩

theorem forbidden_not_clean {bytes i n} (h : ForbiddenAxiom i n) : ¬ Clean bytes i n :=
  fun hc => hc.2 n .refl h

universe u w

open ConLeche.SetTheory ConLeche.SetModel

/-- Con-leche's `Model` shape with membership asserted exactly for clean constants. The proof
point and graph representation are those of `SetTheory`/`SetModel`, not an externally chosen marker. -/
def RelevantModel (V : Type w) [ConLeche.SetTheory V] (env : ConLeche.Env)
    (clean : ConLeche.Name → Prop) : Prop :=
  ∃ cval : ConLeche.Name → (ConLeche.LevelParam → Nat) → V,
    (∀ c ∈ env.consts, clean c.name → ∀ (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V),
      ∃ T, ConLeche.Denotes cval env φ ρ c.toConstantVal.type T ∧ cval c.name φ ∈ˢ T) ∧
    (∀ (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V) (F : V),
      ConLeche.Denotes cval env φ ρ (.const ConLeche.falseName []) F → F = empty) ∧
    (∀ (u : ConLeche.Level) (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V) (E A a b : V),
      ConLeche.Denotes cval env φ ρ (.const ConLeche.eqName [u]) E →
      A ∈ˢ univ (ConLeche.Level.eval φ u) → a ∈ˢ A → b ∈ˢ A →
      app (app (app E A) a) b = eqv a b)

/-- The restricted model is consistent on the empty semantic export, even if every name is
marked clean. This does not assert that the executable accepts a zero-byte input (it requires metadata). -/
theorem relevantModel_empty (V : Type w) [ConLeche.SetTheory V] (clean : ConLeche.Name → Prop) :
    RelevantModel V ConLeche.Env.empty clean := by
  refine ⟨fun _ _ => empty, ?_, ?_, ?_⟩
  · simp [ConLeche.Env.empty]
  · intro φ ρ F h
    cases h with
    | const hf _ => simp [ConLeche.Env.find?, ConLeche.Env.empty] at hf
  · intro u φ ρ E A a b h
    cases h with
    | const hf _ => simp [ConLeche.Env.find?, ConLeche.Env.empty] at hf

/-- A nonempty semantic environment can require membership for every stored constant: its
single inductive denotes the empty proposition and its type denotes the universe of propositions. -/
theorem relevantModel_singleton_false (V : Type w) [ConLeche.SetTheory V] :
    RelevantModel V ⟨[.indInfo ⟨ConLeche.falseName, [], .sort .zero⟩ { all := [ConLeche.falseName] }], []⟩ (fun _ => True) := by
  refine ⟨fun _ _ => empty, ?_, ?_, ?_⟩
  · intro c hc _ φ ρ
    simp only [List.mem_singleton] at hc
    subst c
    exact ⟨_, .sort, empty_mem_univ 0⟩
  · intro φ ρ F h
    cases h
    rfl
  · intro u φ ρ E A a b h
    cases h with
    | const hf _ =>
      simp [ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
        ConLeche.eqName, ConLeche.falseName] at hf

/-- Membership for a clean constant whose type is `False` contradicts the fixed meaning of `False`. -/
theorem RelevantModel.no_false {V : Type w} [ConLeche.SetTheory V] {env clean}
    (h : RelevantModel V env clean) {c} (hc : c ∈ env.consts) (hclean : clean c.name)
    (ht : c.toConstantVal.type = .const ConLeche.falseName []) : False := by
  obtain ⟨cval, hmem, hfalse, _⟩ := h
  obtain ⟨T, hT, hm⟩ := hmem c hc hclean (fun _ => 0) (fun _ => empty)
  rw [ht] at hT
  rw [hfalse _ _ _ hT] at hm
  exact not_mem_empty _ hm

/-- Acceptance is the successful generated `new`/`read` path. `read` includes `flush`, hence
`submit` and `finish`; the trusted contracts in `Kernel.Shell` give its lines and worker checks
sequential meaning. `ok (.Err _, _)`, panic and divergence are not acceptance. The length bound
is the domain of the shell's input contract. `size` is the driver's optional allocation hint. -/
def Accepts {T : Type u} (R : alloc.io.read.Read T) (input : T) (bytes : List Std.U8)
    (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner)
    (size : Option Std.U64) (finalState : parse.Input) : Prop :=
  Shell.Reads R input bytes ∧ bytes.length ≤ Usize.max ∧
    ∃ initial, parse.Input.new threads = ok initial ∧
      parse.Input.read R initial input size = ok (.Ok (), finalState)

/-- The driver's successful result has precisely the process acceptance status. -/
theorem status_zero_iff (error : Option error_ast.Error) :
    verified_driver.status error = ok 0#i32 ↔ error = none := by
  cases error with
  | none => simp [verified_driver.status]
  | some e => cases e <;> simp [verified_driver.status, error_ast.Error.exit_code]

/-- The semantic target for the actual generated accept path; the environment image is fixed
before choosing a set theory. Library and shell models are imported trust boundaries. -/
def MainTheorem : Prop :=
  ∀ {T : Type u} (R : alloc.io.read.Read T) input bytes threads size finalState,
    Accepts R input bytes threads size finalState →
    ∃ env, EnvironmentReads finalState.t finalState.env env ∧
      ∀ (V : Type w) [ConLeche.SetTheory V], RelevantModel V env (Clean bytes finalState)

/-- A theorem record in exporter shape whose declared type resolves to `False` and whose name
is clean. Cleanliness depends on the source proof as well as the final installed environment.
This covers every separately parsed `thm` line in that shape, without restricting its proof term. -/
def CleanFalseDeclaration (bytes : List Std.U8) (i : parse.Input) : Prop :=
  ∃ record ni ti nh th n,
    SourceRecord bytes "thm" record ∧ record.getObjValAs? Nat "name" = .ok ni ∧
    record.getObjValAs? Nat "type" = .ok ti ∧ IndexResolves i.names ni nh ∧
    IndexResolves i.exprs ti th ∧ CNameReads i.env nh n ∧
    ExprReads i.t i.env noLocals th (.const ConLeche.falseName []) ∧ Clean bytes i n

/-- The byte-level consistency target says acceptance is impossible, without requiring a
partial generated function to terminate or return an error. -/
def ByteCorollary : Prop :=
  ∀ (V : Type w) [ConLeche.SetTheory V], ∀ {T : Type u} (R : alloc.io.read.Read T) input bytes threads size finalState,
    CleanFalseDeclaration bytes finalState → ¬ Accepts R input bytes threads size finalState

end

end Kernel.Proof.Spec
