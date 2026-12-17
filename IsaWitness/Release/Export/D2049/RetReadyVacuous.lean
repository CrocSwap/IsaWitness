/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebRetStep

/-!
# `Release.Export.D2049.RetReadyVacuous`: `SvebRetStep.RetReady` is unsatisfiable

The D2157 basis for leaving `SvebM1b.ret_gpr` unexercised (reviewer-2 LOW, 13:28Z). `RetReady r m`
asks every profiling operation to succeed from every state with registers `retRegs r` and memory
`m` while keeping the registers. But `SPESetDataVirtualAddress va` always writes the low 56 bits
of `va` into the data-virtual slot of `SPESampleAddress` (on both TBI branches). So `va = 0` and
`va = 1` cannot both keep the registers: `RetReady r m` is false for every `r` and `m`, and every
statement with `RetReady` among its hypotheses (`SvebM1b.ret_gpr`) is vacuous. Its non-vacuous
replacement is `SvebM1b.ret_gpr_K` (witnessed in `D2049.SvebKit12`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Release.Export.D2049.RetReadyVacuous
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std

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
private theorem setDataVA_low (va : BitVec 64) {s t : State}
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

/-- **`RetReady` is unsatisfiable.** For every `r` and `m`, the profiling operations
`speSetDataVA 0` and `speSetDataVA 1` cannot both succeed and keep the registers from a state with
registers `retRegs r` and memory `m`: the first leaves `0` in the low 56 bits of the data-virtual
slot of `SPESampleAddress`, and the second leaves `1` there. -/
theorem not_retReady (r : Regs) (m : Std.ExtHashMap Nat (BitVec 8)) :
    ¬ IsaWitness.Release.Export.SvebM1b.RetReady r m := by
  rintro ⟨-, h⟩
  let st : State :=
    { (default : State) with regs := IsaWitness.Release.Export.SvebM1b.retRegs r, mem := m }
  obtain ⟨t0, h0, e0, -⟩ := h st (.speSetDataVA 0#64) rfl rfl
  obtain ⟨t1, h1, e1, -⟩ := h st (.speSetDataVA 1#64) rfl rfl
  have l0 : dvLow t0.regs = (0#64).extractLsb' 0 56 := setDataVA_low 0#64 h0
  have l1 : dvLow t1.regs = (1#64).extractLsb' 0 56 := setDataVA_low 1#64 h1
  rw [e0] at l0
  rw [e1] at l1
  have := l0.symm.trans l1
  revert this
  decide

/-- So `SvebM1b.ret_gpr`'s `hreach` hypothesis (whose second conjunct is a `RetReady`) never holds
at a reachable execute state: it is satisfiable only when no execute state is reachable. -/
theorem not_retReady_reach (s0 : State) :
    ¬ IsaWitness.Release.Export.SvebM1b.RetReady
      (Register.SEE.set IsaWitness.Forms.Impl.Forms.Branch.RET.form.seeIndex s0.regs) s0.mem :=
  not_retReady _ _

end IsaWitness.Release.Export.D2049.RetReadyVacuous
