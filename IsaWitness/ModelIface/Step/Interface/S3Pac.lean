/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false

/-- EL1/EL2 `Exception_PACTrap` or `Exception_PACFail` receipt callback
(discharged by `excTakenDone_of_receipt12` in `Cycle`). -/
def PacEl12Done (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ {u mid tE : State} {el : BitVec 2} {rec : ExceptionRecord},
    ExecInvW W sX u →
    (rec.exceptype = .Exception_PACTrap ∨ rec.exceptype = .Exception_PACFail) →
    mid.regs = u.regs → mid.mem = u.mem → mid.tags = u.tags →
    (el = 1#2 ∨ el = 2#2) →
    tE.regs.PSTATE.EL = el →
    (el = EL2 → SimdAccess.el2At u.regs = true) →
    Receipt entrySub el rec u.regs._PC 0 mid tE →
    tE.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR →
    E tE

/-- EL3 `TrapPACUse EL3` callback (discharged by `EL3TrapsAt W sX` in `Cycle`). -/
def PacEl3Callback (W : Footprint) (sX : State) (Iw E : State → Prop) : Prop :=
  ∀ (before : State) (rec : ExceptionRecord),
    ExecInvW W sX before →
    rec.exceptype = .Exception_PACTrap →
    SimdAccess.hasEL3 before.regs = true →
    _get_SCR_EL3_Type_API (Register.SCR_EL3.get before.regs) = 0#1 →
    rec.pavalid = false →
    StepOK (ExecInvW W sX) Iw E (AArch64_TakeException EL3 rec before.regs._PC 0 before)

/-- [F] (D1026): Step-layer PAC call discharge (`Call.pac op`) for `OtherCallsSubDispatchers`. -/
class Facts : Prop where
  pac_step :
    ∀ (_ : ∀ (s t : State) (va : BitVec 64),
        Agree ArchFacts.translationControlLocs s.regs t.regs →
        Translate.cfgAt t va = Translate.cfgAt s va)
      (_ : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
      (_ : EdscrPreserved12)
      {W : Footprint} {sX u : State} {Iw E : State → Prop},
      DataMemoryBacked sX →
      (featureAt sX.regs .FEAT_MTE4 = true → featureAt sX.regs .FEAT_PAuth2 = true) →
      W.Pairwise Exception.Disj →
      ExecInvW W sX u →
      Loc.field .RC ∈ W →
      PacEl12Done W sX E →
      PacEl3Callback W sX Iw E →
      ∀ (op : PacOp),
      StepOK (ExecInvW W sX) Iw E ((Call.pac op).run u)

end IsaWitness.ModelIface.Step.S3Pac
