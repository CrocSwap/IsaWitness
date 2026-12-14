/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false

/-- Generic outcome predicate matching `Cycle.Proof.S3V2.RunOK2` without importing `Cycle.Proof`. -/
def StepOK {α : Type} (Is Iw E : State → Prop)
    (r : EStateM.Result (Sail.Error exception) State α) : Prop :=
  match r with
  | .ok _ t => Is t
  | .error (.User e) t =>
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Iw t)
  | .error _ _ => False

/-- Generic DC/IC translation outcome predicate matching `DcTranslateOutcome`. -/
def DcTrOutcome (W : Footprint) (sX u : State) (Iw E : State → Prop)
    (r : EStateM.Result (Sail.Error exception) State AddressDescriptor) : Prop :=
  (∀ ad u', r = .ok ad u' →
    (IsFault ad = false → ExecInvW W sX u') ∧
    (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧
      (ad.fault.access.acctype == .AccessType_IFETCH) = false ∧
      u'.regs = u.regs ∧ u'.tags = u.tags ∧ Cycle.TakenInv sX u')) ∧
  (∀ e u', r = .error e u' →
    StepOK (ExecInvW W sX) Iw E (.error e u' : EStateM.Result (Sail.Error exception) State Unit))

/-- Generic DC/IC translation contract matching `DcTranslateContract`. -/
def DcTrContract (W : Footprint) (sX : State) (Iw E : State → Prop) : Prop :=
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTrOutcome W sX u Iw E
      ((CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u)) ∧
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTrOutcome W sX u Iw E
      ((CreateAccDescIC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u))

/-- `_EDSCR` preservation across `AArch64_TakeException` at EL1/EL2 (from `Arch.S3El3Traps`). -/
def EdscrPreserved12 : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s t : State),
    (el = 1#2 ∨ el = 2#2) → Exception.Iesb.EntryCtx el s → Exception.CatchQuiet s →
    featureAt s.regs .FEAT_BRBE = false →
    AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t →
    t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR

/-- [F] (D899): Step-layer DC/IC by-VA leaves + abort/trap receipts for `dcByVa_sysLeafOK`. -/
class Facts : Prop where
  dataAbort_receipt :
    ∀ (_ : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt) (_ : EdscrPreserved12)
      {W : Footprint} {sX u before : State} (_ : ExecInvW W sX u)
      (va : BitVec 64) (fault : FaultRecord)
      (_ : Exception.TranslationFaultShape fault)
      (_ : (fault.access.acctype == .AccessType_IFETCH) = false)
      (_ : before.regs = u.regs) (_ : before.tags = u.tags),
      ∃ final mid el rec off,
        AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        (el = 1#2 ∨ el = 2#2) ∧
        (el = EL2 → SimdAccess.el2At u.regs = true) ∧
        final.regs.PSTATE.EL = el ∧
        mid.regs = before.regs ∧ mid.mem = before.mem ∧ mid.tags = before.tags ∧
        Exception.Iesb.Receipt Exception.Iesb.entrySub el rec before.regs._PC off mid final ∧
        (Exception.reportsFar rec.exceptype = true →
          final.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress) ∧
        final.regs.bank_BitVec_32 ._EDSCR = before.regs.bank_BitVec_32 ._EDSCR
  sysTrap24_receipt :
    ∀ (_ : EdscrPreserved12) {W : Footprint} {sX u : State}
      (_ : ExecInvW W sX u) (target : BitVec 2)
      (_ : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)),
      ∃ final mid rec,
        AArch64_SystemAccessTrap target 24 u = .error (.User (.Error_ExceptionTaken ())) final ∧
        rec.exceptype = .Exception_SystemRegisterTrap ∧
        final.regs.PSTATE.EL = target ∧
        mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
        Exception.Iesb.Receipt Exception.Iesb.entrySub target rec u.regs._PC 0 mid final ∧
        final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR
  dcByVa_leaves :
    ∀ {W : Footprint} {sX : State} {Iw E : State → Prop}
      (_ : ∀ u, ExecInvW W sX u → Iw u)
      (_ : ∀ u va fault before, ExecInvW W sX u →
        Exception.TranslationFaultShape fault →
        (fault.access.acctype == .AccessType_IFETCH) = false →
        before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
        ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
          E final)
      (_ : ∀ u target, ExecInvW W sX u →
        (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
        ∃ final,
          AArch64_SystemAccessTrap target 24 u = .error (.User (.Error_ExceptionTaken ())) final ∧
          E final)
      (_ : DcTrContract W sX Iw E)
      (leaf : BitVec 2 → BitVec 2 → BitVec 3 → BitVec 4 → BitVec 3 → BitVec 4 → Int → SailM Unit)
      (_ : leaf ∈
        [DC_CVAC_SysOpsWrite_a3e7839db596aa73, DC_CVADP_SysOpsWrite_2fe8e7b346963113,
         DC_CIVAC_SysOpsWrite_aa1291714e4724c8, DC_CVAP_SysOpsWrite_6979d303ac43aa55,
         IC_IVAU_SysOpsWrite_f40d5c6453a840a5, DC_CVAU_SysOpsWrite_994be56e554e4f7c,
         DC_CGVAC_SysOpsWrite_c31db9a0c232aa17, DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f,
         DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3, DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3,
         DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f, DC_CIGVAC_SysOpsWrite_8404661bd642a412,
         DC_CGVADP_SysOpsWrite_6e93030bf0a27352, DC_CGVAP_SysOpsWrite_884677eb0934135e])
      (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
      (t : Int) (_ : 0 ≤ t ∧ t ≤ 31) (u : State) (_ : ExecInvW W sX u),
      StepOK (ExecInvW W sX) Iw E (leaf el op0 op1 crn op2 crm t u)

  execInvW_same_regs :
    ∀ {W : Footprint} {sX s u : State},
      u.regs = s.regs → Cycle.TakenInv sX u → ExecInvW W sX s → ExecInvW W sX u

end IsaWitness.ModelIface.Step.S3DcVa
