/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemWriteErrEl
import IsaWitness.ModelIface.Step.Internal.MemReadOk.NoSeeWrite

/-!
# `Step.Export.MemWriteOkCall`: error-path non-EL0 & SEE-exclusion export for `Mem_set`

Exports the error-path EL non-EL0 theorems and SEE-exclusion theorems for `Mem_set`,
`Mem_set__1`, and `Mem_set__2` without exposing any `Internal` module in the public import cone.
-/

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.MemWriteOkCall
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
set_option autoImplicit false

section Main
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]

/-- Under `FEAT_TME = false`, not halted, `EDSCR.HDE = 0`, AArch64, any `Error_ExceptionTaken ()`
raised by `Mem_set` lands at EL ≠ 0. -/
theorem memWrite_errEl (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (v : BitVec (sz * 8))
    (s t : State)
    (htme : featureAt s.regs .FEAT_TME = false)
    (hhalt : haltedB s.regs = false)
    (hhde : _get_EDSCR_Type_HDE (edscrB s.regs) = 0#1)
    (hnrw : s.regs.PSTATE.nRW = 0#1)
    (herr : Mem_set va sz acc v s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  have hm : IsaWitness.Std.Mem.MemReadOk.MemErrCtx s :=
    ⟨⟨.inl htme, hhalt, hhde, hnrw⟩, htme⟩
  have h1 := IsaWitness.Std.Mem.MemReadOk.memSet_errCtx va sz acc v s hm
  rw [herr] at h1
  exact h1 rfl

/-- Under `FEAT_TME = false`, not halted, `EDSCR.HDE = 0`, AArch64, any `Error_ExceptionTaken ()`
raised by `Mem_set__1` lands at EL ≠ 0. -/
theorem memWriteP_errEl (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (sz * 8)) (s t : State)
    (htme : featureAt s.regs .FEAT_TME = false)
    (hhalt : haltedB s.regs = false)
    (hhde : _get_EDSCR_Type_HDE (edscrB s.regs) = 0#1)
    (hnrw : s.regs.PSTATE.nRW = 0#1)
    (herr : Mem_set__1 va sz acc ispair v s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  have hm : IsaWitness.Std.Mem.MemReadOk.MemErrCtx s :=
    ⟨⟨.inl htme, hhalt, hhde, hnrw⟩, htme⟩
  have h1 := IsaWitness.Std.Mem.MemReadOk.memSetP_errCtx va sz acc ispair v s hm
  rw [herr] at h1
  exact h1 rfl

/-- Under `FEAT_TME = false`, not halted, `EDSCR.HDE = 0`, AArch64, any `Error_ExceptionTaken ()`
raised by `Mem_set__2` lands at EL ≠ 0. -/
theorem memWritePO_errEl (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair hi : Bool)
    (v : BitVec (sz * 8)) (s t : State)
    (htme : featureAt s.regs .FEAT_TME = false)
    (hhalt : haltedB s.regs = false)
    (hhde : _get_EDSCR_Type_HDE (edscrB s.regs) = 0#1)
    (hnrw : s.regs.PSTATE.nRW = 0#1)
    (herr : Mem_set__2 va sz acc ispair hi v s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  have hm : IsaWitness.Std.Mem.MemReadOk.MemErrCtx s :=
    ⟨⟨.inl htme, hhalt, hhde, hnrw⟩, htme⟩
  have h1 := IsaWitness.Std.Mem.MemReadOk.memSet2_errCtx va sz acc ispair hi v s hm
  rw [herr] at h1
  exact h1 rfl

omit hMF hSF in
/-- `Mem_set` never raises an SEE user exception. -/
theorem memWrite_nonsee (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (v : BitVec (sz * 8))
    (s : State) (x : exception) (t : State) (herr : Mem_set va sz acc v s = .error (.User x) t) :
    IsSEE x = false :=
  IsaWitness.Std.UserView.Decode.SystemNoSee.ArmFull.Functions.Mem_set va sz acc v s x t herr

omit hMF hSF in
/-- `Mem_set__1` never raises an SEE user exception. -/
theorem memWriteP_nonsee (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (sz * 8)) (s : State) (x : exception) (t : State)
    (herr : Mem_set__1 va sz acc ispair v s = .error (.User x) t) :
    IsSEE x = false :=
  IsaWitness.Std.UserView.Decode.SystemNoSee.ArmFull.Functions.Mem_set__1 va sz acc ispair v
    s x t herr

omit hMF hSF in
/-- `Mem_set__2` never raises an SEE user exception. -/
theorem memWritePO_nonsee (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair hi : Bool)
    (v : BitVec (sz * 8)) (s : State) (x : exception) (t : State)
    (herr : Mem_set__2 va sz acc ispair hi v s = .error (.User x) t) :
    IsSEE x = false :=
  IsaWitness.Std.UserView.Decode.SystemNoSee.ArmFull.Functions.Mem_set__2 va sz acc ispair hi v
    s x t herr

end Main
end IsaWitness.ModelIface.Step.Export.MemWriteOkCall
