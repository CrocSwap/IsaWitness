/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.StoreWriteBounds
public import IsaWitness.Cycle.Proof.L6.L5B.StoreAccessOrder

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `StoreLaneRun` — store transfer loops preserve `projRegs` on error -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L5A

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

/-- Error-preservation certificate for SIMD structure store programs: every error preserves
`projRegs` identically (zero vector register mutations). -/
def StoreLaneRun (p : Prog) : Prop :=
  ∀ s e t, p.run s = .error e t → projRegs t = projRegs s

theorem StoreLaneRun.of_branchTail {p : Prog} (h : BranchTail p) : StoreLaneRun p := by
  intro s e t he
  obtain ⟨u, hu⟩ := h.run_ok s
  rw [hu] at he
  cases he

theorem StoreLaneRun.structureExitProg (rn : BitVec 5) (post : Option (BitVec 5))
    (base off : BitVec 64) : StoreLaneRun (LdstKit.structureExitProg rn post base off) :=
  StoreLaneRun.of_branchTail (BranchTail.structureExitProg rn post base off)

theorem StoreLaneRun.storeLane (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog} (hk : StoreLaneRun k)
    (hMemOk : ∀ s b s', (Call.mem (.write addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s = .ok b s' →
      projRegs s' = projRegs s)
    (hMemErr : ∀ s e' s', (Call.mem (.write addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s = .error e' s' →
      projRegs s' = projRegs s) :
    StoreLaneRun (storeStructureLane sz e rt addr acc k) := by
  intro s err t hrun
  exact storeStructureLane_projRegs_on_error sz e rt addr acc hrun (hMemOk s) (hMemErr s) hk

theorem StoreLaneRun.laneAgree_nil {p : Prog} (h : StoreLaneRun p)
    {s t : State} {e : Sail.Error exception} (hrun : p.run s = .error e t) :
    LaneAgree [] (projRegs s) (projRegs t) :=
  LaneAgree.of_eq (h s e t hrun)

theorem StoreLaneRun.rangeTransfer {α : Type}
    (step : Nat → α → (α → Prog) → Prog)
    (hstep : ∀ i a (k : α → Prog), (∀ b, StoreLaneRun (k b)) → StoreLaneRun (step i a k))
    (start n : Nat) (st : α) {k : α → Prog} (hk : ∀ a, StoreLaneRun (k a)) :
    StoreLaneRun (RangeTransfer.programFrom start n step st k) := by
  induction n generalizing start st with
  | zero => exact hk st
  | succ n ih =>
    rw [RangeTransfer.programFrom]
    exact hstep start st _ (fun b => ih (start + 1) b)

end IsaWitness.Cycle.Proof.L6.L5B
