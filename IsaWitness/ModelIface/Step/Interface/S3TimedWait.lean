/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3TimedWait
set_option autoImplicit false

/-- The 4 wait-state registers written on normal-end paths of `Hint_WFE` / `Hint_WFI`. -/
def waitStateLocsTW : List Loc :=
  [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep, .bBitVec_32 ._DormantCtlReg]

/-- EL1/EL2 `Exception_WFxTrap` receipt callback (discharged by `excTakenDone_of_receipt12`). -/
def WfxEl12Done (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ {u mid tE : State} {el : BitVec 2} {rec : ExceptionRecord},
    ExecInvW W sX u →
    rec.exceptype = .Exception_WFxTrap →
    mid.regs = u.regs → mid.mem = u.mem → mid.tags = u.tags →
    (el = 1#2 ∨ el = 2#2) →
    tE.regs.PSTATE.EL = el →
    (el = EL2 → SimdAccess.el2At u.regs = true) →
    Receipt entrySub el rec u.regs._PC 0 mid tE →
    tE.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR →
    E tE

/-- EL3 `Exception_WFxTrap` callback (discharged by `EL3TrapsAt W sX`). -/
def WfxEl3Callback (W : Footprint) (sX : State) (Iw E : State → Prop) : Prop :=
  ∀ (before : State) (rec : ExceptionRecord),
    ExecInvW W sX before →
    rec.exceptype = .Exception_WFxTrap →
    SimdAccess.hasEL3 before.regs = true →
    (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get before.regs) = 1#1 ∨
     _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get before.regs) = 1#1) →
    rec.pavalid = false →
    StepOK (ExecInvW W sX) Iw E (AArch64_TakeException 3#2 rec before.regs._PC 0 before)

/-- [F] (D899): Step-layer timed wait (`Hint_WFE`/`Hint_WFI`) for `timedWait_runOK2_el3`. -/
class Facts : Prop where
  timedWait_el3_step :
    ∀ (_ : EdscrPreserved12)
      {W : Footprint} (_ : W.Pairwise Exception.Disj)
      (_ : ∀ l ∈ waitStateLocsTW, l ∈ W)
      {sX u : State} {Iw E : State → Prop}
      (_ : ExecInvW W sX u)
      (_ : ∀ t, ExecInvW W sX t → E t)
      (_ : WfxEl12Done W sX E)
      (_ : WfxEl3Callback W sX Iw E)
      (tw : TimedWait),
      StepOK (ExecInvW W sX) Iw E ((Call.userSys (.timedWait tw)).run u)

end IsaWitness.ModelIface.Step.S3TimedWait
