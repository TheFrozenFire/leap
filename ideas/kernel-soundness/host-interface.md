# The linked kernel and its host

Milestone 4 connects normally returning executions of a particular deployed kernel to the [session](session-interface.md) and [module](module-interface.md) theorems. Those theorems start at a returned call graph. Here the graph must include the execution of the extracted body, the interpretation of each foreign call at its actual invocation, and the mutations and moves at the public boundary. The two closed returning witnesses use the same interpretation. Semantic obligations about declarations, external sections and query operands remain in the positions fixed by the earlier milestones. The image extension adds operations to this same graph.

## Build and alphabet

Use the Rust consumer surface at `574a24aeff`. Identify a linked instance by the immutable Rust source tree and crate inputs, target and compiler, Charon and Aeneas versions, translation flags and patches, Lean toolchain, generated source digest, and the definitions implementing its external templates. Keep a separate stamp for each deployed executable and invocation mode. It includes the manifest and lock, binary digest, effective profile, features, CPU, layout, overflow, debug and panic settings, codegen units, LTO and PGO inputs. An elaborator worker re-executing the CLI can share a binary stamp; the dispatcher and its worker have different entry paths. For standalone export checking also stamp the kernel binary compiled from its own manifest. A successful build of a library with a different owning profile supplies its own instance only.

The kernel-image stamp, linked definitions and compiled executable inventories are three inputs to the correspondence. The whole unpatched extraction in `c3abae55a7` stamps Rust `574a24aeff`, source digest `d1891534b82cf93e345b496644dbe3d741c70d22d73c30b0cc2eaaaf02a5c988`, generated digest `ba5ff916b9a9b86e47552888f3396a2084c445d1e05195ac29e0afcf369a4e36`, Charon `90d3f8dc`, Aeneas `03c159c3` and Lean `v4.36.0-rc2`. Recheck every transported lemma, including reachable callbacks, model definitions and observers, against that generated tree. This stamp identifies the proof input. Executable correspondence and closure discharge are separate deliveries.

For each mode start the inventory at its actual compiler-resolved consumer roots. Follow indirect targets, monomorphized callbacks and error closures. At the kernel boundary record the operation and argument/return projection. Re-enter the body to inventory its internal dependencies. The elaborator, its worker and the `leap` CLI give `LeapAlphabet b`. The standalone NDJSON checker and its `snapshot EXPORT` mode give a separate extension. Register pool creation/binding and `with_limits` as host effects on the enclosed calls. Include the six lifted naming/inspection cases and the seven additional module cases of the module interface. Snapshot and reader roots can be inventoried before their logical proofs. The scope of the present conclusion is the intersection with the implemented session/module alphabet. A missing operation in the inventory would invalidate the coverage argument even if the Lean call type happened to contain it.

## Execution and projection

Let `s` range over concrete model states, including process identity and incarnation, object store, thread-local scopes, checking pools, channels, atomics, open file/mapping identities and owned ABI handles. A value of type `Input` in the session call graph is a projection of this state. For a stateful call retain the returned receiver and the state of surviving aliases in this projection. An execution is parameterized by one legal host schedule for its whole duration. The schedule can supply environmental choices such as a channel delivery, an atomic read or an I/O result at their legal program points. The executed Rust branches determine the kernel verdicts.

~~~text
ReturnsAt b s k args result s' :=
  there exists a finite trace from enter(k,args) to its ABI return
  under b's linked body, starting in s and ending in s', yielding result.
Run b s₀ [] s := s = s₀
Run b s₀ (xs ++ [x]) s := there exists t, Run b s₀ xs t and ReturnsAt b t x.k x.args x.ret s
~~~

`Run` elides between-call actions from the notation. Execute each modeled drop, resource-scope transition and allowed external interleaving in order before the next call. Do this once, even when the previous call ended on a Rust error. Internally, trace evaluation sequences the generated binds, catches, closures and outstanding tasks. Keep the inner Rust `Err` as a normal result. An escaping unwind, process abort or divergence terminates that returned prefix. If unwind is caught inside the call, continue with the state at its handler, including output written before unwinding. The permitted caller and ABI lifetimes, including the no-reuse condition after an escaping unwind for an unwind build, are the run-selection conditions of §5 of the end statement.

`HostRep b s st` is the following boundary relation.

| Component | Equation |
| --- | --- |
| Inputs and tokens | A live ID names its unique allocation or token-creation event. Lookup returns its current projected value. Moves consume caller possession according to the signature. A borrowed checkpoint remains usable as an argument after a refusal or a successful borrowed commit. |
| Checkpoint owners | Each materialized owner is associated to its actual process and successful atomic draw. Active stacks give the raw input owner and saved parents through that association. Draws burned before a refusal are in the process history. |
| Workers and checking stores | Dispatched handles are the receivers of their own deliveries. Each fork names its base, outstanding lease and returned or still-owned store. Captured job resolutions, limits and map keys come from the dispatch input. A drop may release an alias while a lease still protects the base. |
| Views and sections | On the named receiver, recover its root flag, installation and declaration maps, active view, routes, partial mask, owner map, live marks and section registry from the physical structures. A compound artifact token relates both private owner identities to the same opening event. |
| Resources and immutable data | Thread-local scope, worker captures, cancellation loads and consumption are read at their actual sites. A mapped byte range names a backing incarnation with its immutable contents and live borrow. Each product refers to its creating event or successful destination rename. Other inputs' pre-existing cells, tokens and published bytes satisfy their frame equations. |

Define `project` on a returning execution by projecting the ABI arguments and actual result, keeping the pre-state after caller drops, the returned receiver, input/token moves and ordered public host effects. For a declaration observation compute the map delta by the before/after lookup equations and canonical role order. For an artifact opening compute the embedded settlement and surviving marks by the signed journal. A compiler callback inside an entry has its place in the trace and contributes no separate fabricated public call. Input events do not need to be densely numbered in each receiver's own history.

~~~text
returned_step_adequate :
  HostRep b s st → ReturnsAt b s k args r s' →
  StepPinned b st (project this return) ∧ HostRep b s' (project this return).post

returned_prefix_adequate :
  Run b initial xs s → ExecPinned b (project xs) ∧ HostRep b s (endState (project xs))

linked_prefix_lifts :
  ExecPinned b p → ∃ xs s, Run b initial xs s ∧ project xs = p
~~~

Here `initial` is the initial state for the supported mode with empty public possession. `linked_prefix_lifts` is about executions of the reference interpreter. Real-return coverage goes separately from the deployed implementation to this interpreter, not from an arbitrary model schedule to a particular installed machine. For stateful sites define `ExecPinned` with a common hidden interpreter state across successive events (equivalently existentially project one complete linked run); prove agreement with the signed local body equations at pure subcalls and pass the actual seam return to every continuation. Projecting each step with an independently chosen pre-state would lose owner and delivery identity. If the generated image treats `next_checkpoint` as one stateless constant, instantiate a translated stateful call or factor the caller at the draw and prove the factorization against Rust. The old pure constant cannot witness two different successful draws. Apply the same criterion to cancellation and changing cache/resource observations. Record each such adapter in the extraction relation for the build.

## Consumption by the earlier milestones

For a fixed build and mode, instantiate the algebraic fields of `ExtractionAndHostPremises` from the linked values and the reviewed host correspondence, plus the per-use lemmas in the refinement. Use the actual pool, closure and catch implementations to obtain the returned-worker judgments. Use `HostRep` and the draw induction for `ReturnedOwners b A`. Use the verifier's structural frame at the actual cache and terms, and the native arithmetic theorem at the consuming world. These four terms have the telescopes in the signed session refinement, including all their physical entry hypotheses. `hNatStep` is specialized to the authorized row and result at the actual context. The combined theorem takes no global law that a verifier or a checker is sound by virtue of returning success.

~~~text
session_host_sound fullInd b A (hA : ∀ c, A c → SessionCall c) :=
  M1Witnesses b ∧ SessionReturns fullInd b A
module_host_sound b :=
  M1Witnesses b ∧ ModuleReturns b
~~~

Here `SessionReturns` and `ModuleReturns` are the signed per-prefix propositions with their original alphabet, physical/semantic quantifier order and the full or positional arm indicated by the instance. Instantiate their suppliers, including `BlockCalls`, then pair the per-prefix proof with the two closed witnesses at this build. For an actual supported run apply `returned_prefix_adequate`, and establish `Live` from its documented handle preconditions or the consumer's handle-production proof. For a theorem on a graph-selected prefix use `linked_prefix_lifts` to recover provenance for state-sensitive host fields. At an image/reader root use its own consumer theorem before claiming the full consumer alphabet. The proof checker and Rust/MIR translation correspondence remain the named metatheoretic boundaries. The standard library, OS and hardware operations used in this argument have a shared operational interpretation and separately reviewed real-return correspondence.
