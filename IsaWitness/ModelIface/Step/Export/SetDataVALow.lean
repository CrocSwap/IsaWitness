/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import ArmFull.DefsP.G_1
public import ArmFull.Fn.M0020
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import ArmFull.Fn.M0204
public import IsaWitness.ModelIface.Step.Cycle.CycleNoMEDefs
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME

/-!
# `ModelIface.Step.Export.SetDataVALow`: what `SPESetDataVirtualAddress` leaves in its slot

* `setDataVA_low`: a successful `SPESetDataVirtualAddress va` leaves the low 56 bits of `va` in
  the data-virtual slot of `SPESampleAddress` (`dvLow`), on both TBI branches.

Model-level step for `Release.Export.D2049.RetReadyVacuous` (rwcheck C9: the model's
`SPESetDataVirtualAddress` is unfolded here, in the model-interface namespace).
-/

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.SetDataVALow
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false

/-- The low 56 bits of `SPESampleAddress`'s data-virtual slot. -/
def dvLow (r : Regs) : BitVec 56 :=
  ((Register.SPESampleAddress.get r)[SPEAddrPosDataVirtual]!).extractLsb' 0 56

/-- Writing all 64 bits leaves the low 56 bits of the value written. -/
theorem bits64 (y va : BitVec 64) :
    (BitVec.updateSubrange y 63 0 (Sail.BitVec.extractLsb va 63 0)).extractLsb' 0 56 =
      va.extractLsb' 0 56 := by
  ext i hi
  simp [BitVec.updateSubrange, BitVec.updateSubrange', Sail.BitVec.extractLsb,
    BitVec.getElem_extractLsb']
  omega

/-- Writing bits 55..0 leaves the low 56 bits of the value written. -/
theorem bits56 (y va : BitVec 64) :
    (BitVec.updateSubrange y 55 0 (Sail.BitVec.extractLsb va 55 0)).extractLsb' 0 56 =
      va.extractLsb' 0 56 := by
  ext i hi
  have hC : (18374686479671623680#64).getLsbD i = false :=
    (show ∀ j < 56, (18374686479671623680#64).getLsbD j = false by decide) i hi
  have h64 : i < 64 := by omega
  have h55 : i ≤ 55 := by omega
  simp [BitVec.updateSubrange, BitVec.updateSubrange', Sail.BitVec.extractLsb,
    BitVec.getElem_extractLsb', h64, h55]
  intro hc
  rw [← BitVec.getLsbD_eq_getElem h64, hC] at hc
  cases hc

/-- A vector update read back at the slot it wrote. -/
theorem get_set2 (v : Vector (BitVec 64) 32) (x : BitVec 64) : (v.set! 2 x)[2]! = x := by
  simp [Vector.set!]

set_option maxRecDepth 20000 in
/-- A successful `SPESetDataVirtualAddress va` leaves the low 56 bits of `va` in the slot. -/
theorem setDataVA_low (va : BitVec 64) {s t : State}
    (h : SPESetDataVirtualAddress va s = .ok () t) : dvLow t.regs = va.extractLsb' 0 56 := by
  unfold SPESetDataVirtualAddress at h
  simp only [bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, pure,
    EStateM.pure] at h
  split at h
  · split at h
    · split at h
      · simp only [EStateM.bind, EStateM.get, EStateM.pure, EStateM.modifyGet,
          EStateM.Result.ok.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [dvLow, vectorUpdate, show SPEAddrPosDataVirtual = 2 from rfl]
        simp [bits64]
      · simp only [EStateM.bind, EStateM.get, EStateM.pure, EStateM.modifyGet,
          EStateM.Result.ok.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [dvLow, vectorUpdate, show SPEAddrPosDataVirtual = 2 from rfl]
        simp [bits56]
    · cases h
  · cases h

end IsaWitness.ModelIface.Step.SetDataVALow
