/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrEl
import IsaWitness.ModelIface.Step.Internal.MemReadOk.NoSee

/-!
# `Step.Export.MemReadOkCall`: error-path non-EL0 & SEE-exclusion export for `Mem_read`

Exports the error-path EL non-EL0 theorems and SEE-exclusion theorems for `Mem_read` and
`Mem_read__1` without exposing any `Internal` module in the public import cone.
-/

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.MemReadOkCall
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
set_option autoImplicit false

/-- Error-path context for `Mem_read` / `Mem_read__1` (foundational statement, no internal
imports): debug counts initialized, `FEAT_TME = false`, not halted, `EDSCR.HDE = 0`, AArch64. -/
def MemErrCtx (s : State) : Prop :=
  (s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 ∧
   s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 ∧
   s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) ∧
  featureAt s.regs .FEAT_TME = false ∧
  haltedB s.regs = false ∧
  _get_EDSCR_Type_HDE (edscrB s.regs) = 0#1 ∧
  s.regs.PSTATE.nRW = 0#1

section Main
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]

/-- Under `MemErrCtx`, any `Error_ExceptionTaken ()` raised by `Mem_read` lands at EL ≠ 0. -/
theorem memRead_errEl (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (s t : State)
    (hs : MemErrCtx s)
    (herr : Mem_read va sz acc s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  have hm : IsaWitness.Std.Mem.MemReadOk.MemErrCtx s :=
    ⟨⟨.inl hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩, hs.2.1⟩
  have h1 := IsaWitness.Std.Mem.MemReadOk.memRead_errCtx va sz acc s hm
  rw [herr] at h1
  exact h1 rfl

/-- Under `MemErrCtx`, any `Error_ExceptionTaken ()` raised by `Mem_read__1` lands at EL ≠ 0. -/
theorem memReadP_errEl (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (s t : State) (hs : MemErrCtx s)
    (herr : Mem_read__1 va sz acc ispair s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  have hm : IsaWitness.Std.Mem.MemReadOk.MemErrCtx s :=
    ⟨⟨.inl hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩, hs.2.1⟩
  have h1 := IsaWitness.Std.Mem.MemReadOk.memReadP_errCtx va sz acc ispair s hm
  rw [herr] at h1
  exact h1 rfl

omit hMF hSF in
/-- `Mem_read` never raises an SEE user exception. -/
theorem memRead_nonsee (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (s : State)
    (x : exception) (t : State) (herr : Mem_read va sz acc s = .error (.User x) t) :
    IsSEE x = false :=
  IsaWitness.Std.UserView.Decode.SystemNoSee.ArmFull.Functions.Mem_read va sz acc s x t herr

omit hMF hSF in
/-- `Mem_read__1` never raises an SEE user exception. -/
theorem memReadP_nonsee (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (s : State) (x : exception) (t : State)
    (herr : Mem_read__1 va sz acc ispair s = .error (.User x) t) :
    IsSEE x = false :=
  IsaWitness.Std.UserView.Decode.SystemNoSee.ArmFull.Functions.Mem_read__1 va sz acc ispair
    s x t herr

end Main
end IsaWitness.ModelIface.Step.Export.MemReadOkCall
