# Design Proposal: Non-Vacuous Statement of L2 C2 Conformance (`GB10SiliconConforms`)

**Context**: Reviewer-2 flagged `IsaWitness.Chip.GB10.MemModel.C2_GB10SiliconConforms` as vacuous
(HIGH-1) because `observed : CandidateExec E → Prop` is a caller-supplied free parameter that any
consumer can instantiate with `fun _ => False` or `fun ex => Cat.Consistent gb10Variant ex`.
This 1-page note presents three concrete design options for Doug's decision.

---

## Option A (Recommended): Abstract Hardware-Run Record + Bridge Abstraction (OSWitness D1583 Pattern)

Mirror `OSWitness.Deploy.Trust` / `G-exec` (D1583/D1589):

```lean
/-- Abstract record of a real EL0 multi-PE run on GB10 silicon (no constructor/axiom). -/
structure GB10HwRun where
  program : List (Addr × BitVec 32)   -- pinned executable image / litmus code
  finalRegs : ThreadId → RegId → BitVec 64
  finalMem : Addr → UInt8

/-- Deployment-supplied execution predicate (parameter, never defined; checked by a G-exec-style gate). -/
structure GB10SiliconDeployment where
  Executes : GB10HwRun → Prop

/-- C2 Conformance Premise (L2, statement only): every real GB10 run of a program is explained by a
    well-formed, thread-semantics-faithful CandidateExec that is Cat.Consistent under gb10Variant. -/
def C2_GB10SiliconConforms (D : GB10SiliconDeployment) : Prop :=
  ∀ r : GB10HwRun, D.Executes r →
    ∃ (E : Type) (ex : CandidateExec E),
      Bridge.ThreadSemantics r.program ex ∧
      Bridge.MatchesOutcome ex r.finalRegs r.finalMem ∧
      ex.WellFormed gb10Variant ∧
      Cat.Consistent gb10Variant ex
```

- **Why non-vacuous**: `D.Executes` is an opaque deployment parameter (like `OSWitness.Deploy.V1`'s
  `Executes`), enforced by a `G-exec`-style gate so no Lean definition can instantiate it to `False`
  or `Consistent`. Top-level end-to-end theorems take `(D : GB10SiliconDeployment)` and
  `(hc2 : C2_GB10SiliconConforms D)` and conclude `∀ r, D.Executes r → P r`.
- **What it needs from AX-bridge**: B3 `Bridge.ThreadSemantics` (per-thread Sail `MemReify` trace →
  `CandidateExec` with `po`, `iico`, `rmw`, `rf`/`co` well-formedness) and `Bridge.MatchesOutcome`
  (final register/memory state extraction).
- **Fit with P5 evidence**: Directly matches `litmus7` (which observes `(program, finalRegs, finalMem)`
  on GB10 silicon and checks whether a `Cat.Consistent` execution explains it).

---

## Option B: Program-Indexed Concrete Outcome Predicate (Litmus-First, No `GB10HwRun`)

Keep C2 parameterized by a deployment-level `ObservedOutcome : Program → FinalState → Prop`
(still gated like `G-exec`), without introducing a `GB10HwRun` wrapper:

```lean
def C2_GB10OutcomeConforms (Observed : Program → FinalState → Prop) : Prop :=
  ∀ prog st, Observed prog st →
    ∃ (E : Type) (ex : CandidateExec E),
      Bridge.ThreadSemantics prog ex ∧
      Bridge.FinalStateOf ex = st ∧
      Cat.Consistent gb10Variant ex
```

- **Pros**: Simpler type; 1-to-1 with `litmus7` / `herd7` outcome comparison.
- **Cons**: Still requires a `G-exec`-style gate on `Observed`, and cannot express intermediate-step
  observations (e.g., syscalls/faults in `OSWitness.Deploy.SeqAArch64` split W1) without lifting to
  a trace/run record as in Option A.
- **What it needs from AX-bridge**: Same B3 `Bridge.ThreadSemantics` + `Bridge.FinalStateOf`.

---

## Option C: Split C2 into (i) Structural Model Premise (Now) + (ii) Bridge-Wired Premise (After B3)

If Doug wants L2 to pass review *before* B3 (`Bridge.ThreadSemantics`) lands:
- Remove the free `observed` parameter from `Chip/GB10/MemModel.lean` for now; keep `gb10Variant`,
  `gb10MixedVariant`, and the `GB10HwRun` / `GB10SiliconDeployment` types in `Chip/GB10/MemModel.lean`,
  and defer the full `C2_GB10SiliconConforms` statement (Option A) to the post-B3 integration module
  (or parameterize `C2` by a `BridgeInterface` record that B3 will instantiate).
- **Pros**: Zero vacuous `Prop` on `main` today; clean dependency order (`MemModel` → `Bridge` → `C2`).
- **Cons**: Delays the final `C2` statement until B3 lands.

---

## Recommendation

**Option A** (with **Option C** staging if we want L2 green immediately while B3 is in flight):
Option A reuses the exact `Executes` + `G-exec` trust architecture already decided in D1583/D1589
for `OSWitness`, directly connects to the W1 split of `SeqAArch64` (single-PE Sail + Arm T1 + C2),
and matches the P5 `litmus7` evidence ledger verbatim.
