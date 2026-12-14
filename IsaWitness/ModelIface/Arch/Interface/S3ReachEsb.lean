/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Arch.S3ReachEsb
set_option autoImplicit false

/-- Register state reached at pre-fetch state `s4` from cycle start `s`. -/
def s4Regs (r : Regs) : Regs :=
  { r with
    bank_BitVec_32 := (r.bank_BitVec_32.set ._EDSCR
      (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1)),
    ShouldAdvanceIT := false,
    ShouldAdvanceSS := true }

/-- [F] (D899): Arch-layer `ReachExec` 5-reg ESB transport and pre-fetch `s4` relation. -/
class Facts : Prop where
  reachExec_esb_eq :
    ∀ {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
      (_ : Debug.UserCtx s) (_ : featureAt s.regs .FEAT_TME = false)
      (_ : EdesrZero s.regs) (_ : BttNotReset s.regs)
      (_ : ReachExec s sF sX drawn w),
      sX.regs.PSTATE.A = s.regs.PSTATE.A ∧
      sX.regs.FeatureImpl = s.regs.FeatureImpl ∧
      Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs ∧
      Register.HCR_EL2.get sX.regs = Register.HCR_EL2.get s.regs ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get sX.regs) =
        _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs)
  reachFetch_s4_rel :
    ∀ {s s4 : State} {drawn : __InstrEnc × BitVec 32}
      (_ : Debug.UserCtx s) (_ : featureAt s.regs .FEAT_TME = false)
      (_ : EdesrZero s.regs) (_ : BttNotReset s.regs)
      (_ : ReachFetch s s4 drawn),
      s4.regs = s4Regs s.regs ∧ s4.mem = s.mem ∧ s4.tags = s.tags ∧ s4.events = s.events

  reachExec_dczid_eq :
    ∀ {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
      (_ : Debug.UserCtx s) (_ : featureAt s.regs .FEAT_TME = false)
      (_ : EdesrZero s.regs) (_ : BttNotReset s.regs)
      (_ : ReachExec s sF sX drawn w),
      Register.DCZID_EL0.get sX.regs = Register.DCZID_EL0.get s.regs

end IsaWitness.ModelIface.Arch.S3ReachEsb
