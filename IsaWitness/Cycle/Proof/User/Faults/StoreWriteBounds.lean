/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.LaneAgree
public import IsaWitness.Cycle.Proof.User.Faults.BranchTail
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section

/-! # L5B (`M3`): `StoreWriteBounds` — store lane steps never modify vector regs (D1124) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Lanes

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- A single `storeStructureLane` step reduces directly to a `Mem_write` call followed by `k`. -/
theorem storeStructureLane_run (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) (k : Prog) (s : State) :
    (storeStructureLane sz e rt addr acc k).run s =
      match (Call.mem (.write addr sz.lane.bytes acc
        (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s with
      | .ok _ s' => k.run s'
      | .error err s' => .error err s' := by
  simp only [storeStructureLane, Prog.run, bind, EStateM.bind, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get]
  cases (Call.mem (Mem.Call.write addr sz.lane.bytes acc
    (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s <;> rfl

/-- If `Mem_write` preserves `projRegs` on error and `k` preserves `projRegs` on error, then
`storeStructureLane` preserves `projRegs` on error (zero SIMD destination writes). -/
theorem storeStructureLane_projRegs_on_error (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog} {s t : State}
    {err : Sail.Error exception}
    (hrun : (storeStructureLane sz e rt addr acc k).run s = .error err t)
    (hMemOk : ∀ b s', (Call.mem (.write addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s = .ok b s' →
      projRegs s' = projRegs s)
    (hMemErr : ∀ e' s', (Call.mem (.write addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s = .error e' s' →
      projRegs s' = projRegs s)
    (hk : ∀ s' e' u', k.run s' = .error e' u' → projRegs u' = projRegs s') :
    projRegs t = projRegs s := by
  rw [storeStructureLane_run] at hrun
  cases hm : (Call.mem (.write addr sz.lane.bytes acc
    (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s with
  | ok b s' =>
    rw [hm] at hrun
    exact (hk s' err t hrun).trans (hMemOk b s' hm)
  | error e' s' =>
    rw [hm] at hrun
    cases hrun
    exact hMemErr err t hm

/-- `storeStructureLane` yields `LaneAgree []` on error (no vector register can change). -/
theorem storeStructureLane_laneAgree_nil (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog} {s t : State}
    {err : Sail.Error exception}
    (hrun : (storeStructureLane sz e rt addr acc k).run s = .error err t)
    (hMemOk : ∀ b s', (Call.mem (.write addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s = .ok b s' →
      projRegs s' = projRegs s)
    (hMemErr : ∀ e' s', (Call.mem (.write addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)))).run s = .error e' s' →
      projRegs s' = projRegs s)
    (hk : ∀ s' e' u', k.run s' = .error e' u' → projRegs u' = projRegs s') :
    LaneAgree [] (projRegs s) (projRegs t) :=
  LaneAgree.of_eq (storeStructureLane_projRegs_on_error sz e rt addr acc hrun hMemOk hMemErr hk)

/-- `structureExitProg` never errors, so any error-preservation obligation on it holds vacuously. -/
theorem structureExitProg_no_error (rn : BitVec 5) (post : Option (BitVec 5))
    (base off : BitVec 64) (s : State) (e : Sail.Error exception) (t : State)
    (h : (structureExitProg rn post base off).run s = .error e t) : False := by
  obtain ⟨u, hu⟩ := (BranchTail.structureExitProg rn post base off).run_ok s
  rw [hu] at h
  cases h

end IsaWitness.Cycle.Proof.User.Faults
