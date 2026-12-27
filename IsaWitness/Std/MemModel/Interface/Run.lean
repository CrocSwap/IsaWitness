/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.Thread

/-!
# Thin Foundational Interface for Run-Level Memory Conformance (Option B, B2, Rule 7)

Definitions ONLY (zero proofs, zero tactics, 100% chip-agnostic per D1629) so both
`IsaWitness.Std.MemModel.Conformance` and `IsaWitness.Std.MemModel.Bridge.*` can share
`AtomicAgent`, `HwRunStep`, `HwRunTrace`, `RunChainObligation`, `OSAtomicObligation`,
and the Option B multi-agent run-level interface (`RunEv`, `RealizesRunV2`,
`ConformsRunV2`, `boundaryOrder`, `BlocksAtBoundaries`, `ConformsRunV2B`).

Guards (reviewer-2, `docs/memmodel/O-LINUX-B.md`):
* `RealizesRunV2` leaves BOTH `rf` and `co` existential (constrained only by `WellFormed`
  and init-write minimality, never pre-fixed to linearized order).
* Each atomic step `i` gets its own `tid := some (i.val + 1)` (distinct from user `tid = 0`
  and from every other atomic step `j ≠ i`), so cross-step communication involving any atomic
  step is external (`ext`, hence in `Cat.obs ⊆ Cat.ob`).
* `BlocksAtBoundaries` is `Irreflexive (rPlus (rUnion (Cat.ob v ex) (boundaryOrder R)))`:
  `Cat.ob` is acyclic together with step-boundary order for external atomic writes (satisfiable
  even when steps touch unrelated addresses, unlike requiring `Cat.ob` to contain `boundaryOrder`).
-/

namespace IsaWitness.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- Who performs an atomic (non-cycle) step of a run: the OS on the thread's behalf (an exception
entry up to its return), or the environment (another agent: timer page, page-table flags, …). -/
inductive AtomicAgent where
  | os
  | env

/-- One step of a run: a hardware cycle (its observed trace), or an atomic OS/environment step
with the bytes it writes. -/
inductive HwRunStep where
  | cycle (tr : HwTrace)
  | atomic (who : AtomicAgent) (writes : List (Addr × BitVec 8))

/-- A run as observed: the initial memory and its steps in order. -/
structure HwRunTrace where
  init : Addr → BitVec 8
  steps : List HwRunStep

/-- Per-step non-init event carrier (lives in `Type 0`). -/
abbrev HwRunStep.evType : HwRunStep → Type
  | .cycle tr => { e : tr.carrier // (tr.base.ev e).tid.isSome = true }
  | .atomic _ ws => Fin ws.length

end
end IsaWitness.Std.MemModel.Conformance
