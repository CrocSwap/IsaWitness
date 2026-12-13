/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model.Add3
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.LS64V0.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableFpModel.Defs

@[expose] public noncomputable section

/-! # Cycle.S3.Calls: foundational (statements only; text verbatim from the signed-statement
reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean (old tree; missing from the refset
-- closure)
namespace IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- A program suffix with no call and no raise other than SEE, UNDEFINED, UNPREDICTABLE: it cannot
take an exception. -/
def Prog.Late (p : Prog) : Prop := p.Calls [] ∧ p.Raises [.undefined, .see, .unpredictable]

end IsaWitness.Std

-- source: IsaWitness/Std/Cycle/Kit/Receipt/Defs/Transport.lean (old tree; missing from the refset
-- closure)
namespace IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- The registers the entry's queries read, as a footprint: PSTATE in full (`nzcv` and every
`PField`), the feature set, the security/routing/translation controls and vector bases, and
`__ThisInstrEnc`. -/
def entryReadLocs : List Loc :=
  [.nzcv] ++
  ([PField.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .BTYPE, .ZA, .SM, .ALLINT,
      .SS, .IL, .EL,
    .nRW, .SP, .Q, .GE, .SSBS, .IT, .J, .T, .E, .M].map .pstate) ++
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_32 .SCR, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR_EL3,
   .bBitVec_64 .GCSCR_EL1, .bBitVec_64 .GCSCR_EL2, .bBitVec_64 .GCSCR_EL3,
   .bBitVec_64 .VBAR_EL1, .bBitVec_64 .VBAR_EL2, .bBitVec_64 .VBAR_EL3,
   .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3, .field .«__ThisInstrEnc»]

end IsaWitness.Std.Exception.Iesb

-- source: IsaWitness/Std/Cycle/Proof/S3TerminalCallStrict/Defs.lean (old tree; missing from the
-- refset closure)
namespace IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- Every register update avoids `R` unless a late suffix follows it; a call either never satisfies
`Term` and keeps the strong mode, or always satisfies `Term` and only late suffixes follow it (a
`Term` call is never mid-program). -/
def Prog.ViewQuietTS (R : List Loc) (Term : ∀ {α : Type}, Call α → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp k => ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧ Prog.ViewQuietTS
      R Term k) ∨ k.Late
  | .bump _ k => Prog.ViewQuietTS R Term k
  | .skip _ k => Prog.ViewQuietTS R Term k
  | .peek _ k => ∀ v, Prog.ViewQuietTS R Term (k v)
  | .choose _ _ k => ∀ v, Prog.ViewQuietTS R Term (k v)
  | .test _ t e => Prog.ViewQuietTS R Term t ∧ Prog.ViewQuietTS R Term e
  | .call c k => ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ViewQuietTS R Term (k v)) ∨ ((∀ s, Term (c s)) ∧ ∀
      v, (k v).Late)
  | .raise _ => True

end IsaWitness.Std

-- source: IsaWitness/Std/Cycle/Proof/S3TakenQ.lean (old tree; missing from the refset closure)
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- Terminal calls of `PartTaken`: `Call.sys (.writePState ..)` (MSR DAIFSet/DAIFClr/DIT/SSBS/TCO;
boss 6940), generic `Call.sys (.read ..)` / `(.write ..)` (MRS/MSR through `Mrs.fullExec`'s last
call; pipeline), and the user system calls `Call.userSys (.read ..)`, `(.write ..)`, `(.msrImm
..)`, `(.keyed ..)` (MRS/MSR NZCV, DAIF, ...; boss bdbf) and `(.hint ..)` (SEVL/BTI/CHKFEAT
write only `ExecW`-frame state; `S3UserSysHint`). Such a call may write entry reads, so it may
only be a form's last call (`Prog.ViewQuietTS`) and its normal results keep only `ExecW`. -/
def PartTakenTerm : ∀ {α : Type}, Call α → Prop
  | _, .sys (.writePState _ _) => True
  | _, .sys (.read _ _ _ _ _ _) => True
  | _, .sys (.write _ _ _ _ _ _) => True
  | _, .userSys (.read _ _) => True
  | _, .userSys (.write _ _) => True
  | _, .userSys (.msrImm _ _ _ _ _) => True
  | _, .userSys (.keyed _ _) => True
  | _, .userSys (.hint _) => True
  | _, _ => False

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3ExcCallsSveSme/Defs.lean (old tree; missing from the refset
-- closure)
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception

/-- Widened liveness kind predicate including `Exception_SVEAccessTrap` and
`Exception_SMEAccessTrap` (family-agnostic, downstream of `EntryLiveness`). -/
def EntryLivenessKindExt (kind : Exception) : Prop :=
  EntryLivenessKind kind ∨ kind = .Exception_SVEAccessTrap ∨ kind = .Exception_SMEAccessTrap ∨ kind
      = .Exception_LDST64BTrap

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3El3Traps/Defs.lean (old tree; missing from the refset
-- closure)
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception

/-- The EL3 SVE/SME enable trap: EL3 implemented and `CPTR_EL3` blocks SVE or SME. -/
def EL3VecTrap (r : Regs) : Prop :=
  (SimdAccess.hasEL3 r && (VectorEnable.el3Blocked false r || VectorEnable.el3Blocked true r)) =
      true

/-- The EL3 ST64BV0 trap: EL3 implemented and `SCR_EL3.EnAS0 = 0`. -/
def EL3As0Trap (r : Regs) : Prop := (Regime.haveEL r EL3 && LdstKit.scrAS0 r) = true

/-- The exception calls that target EL3 under EL3 state L1 leaves open. -/
def EL3TrapCall (u : State) : Exc → Prop
  | .fpAccessTrap el => el = 3#2 ∧ (SimdAccess.hasEL3 u.regs && SimdAccess.el3TrapEnabled u.regs) =
      true
  | .takeException el rec _ _ =>
      el = 3#2 ∧ (EL3VecTrap u.regs ∨ EL3As0Trap u.regs) ∧
      EntryLivenessKindExt rec.exceptype ∧
      rec.pavalid = false ∧
      Exception.reportsFar rec.exceptype = false ∧
      (ExceptionClass.ofException rec.exceptype).writesFar = false
  | _ => False

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3TakenQ.lean (old tree; missing from the refset closure)
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.Branch

/-- Call-site arguments for `Exc` calls (all 10 constructors wired!). `callSupervisor`,
`softwareBreakpoint`, `branchTargetException`, `checkSupervisorTrap`, `spAlignmentFault`, and
`undefinedFault` are unconditional (`True`); `alignmentAbort` needs only non-LS64 data access;
`fpAccessTrap`, `systemAccessTrap`, and `takeException` expose their EL3/kind side conditions. -/
def ExcCallPremise (u : IsaWitness.Std.State) : Exc → Prop
  | .callSupervisor _ => True
  | .softwareBreakpoint _ => True
  | .branchTargetException _ => True
  | .checkSupervisorTrap _ => True
  | .spAlignmentFault => True
  | .undefinedFault => True
  | .alignmentAbort _ acc => acc.ls64 = false ∧ (acc.acctype == .AccessType_IFETCH) = false
  | .fpAccessTrap el => el = 1#2 ∨ (el = 2#2 ∧ SimdAccess.el2At u.regs = true)
  | .systemAccessTrap el ec =>
      (ec = 0 ∨ ec = 7 ∨ ec = 24) ∧ (el = 1#2 ∨ (el = 2#2 ∧ SimdAccess.el2At u.regs = true))
  | .takeException el rec _ _ =>
      (el = 1#2 ∨ (el = 2#2 ∧ SimdAccess.el2At u.regs = true)) ∧
      EntryLivenessKindExt rec.exceptype ∧
      rec.pavalid = false ∧
      Exception.reportsFar rec.exceptype = false ∧
      (ExceptionClass.ofException rec.exceptype).writesFar = false

/-- The EL3 WFx trap (`SCR_EL3.TWE` / `TWI`, boss "Extend EL3TrapCall"): EL3 implemented, a WFx trap
record, and the trap bit set. `AArch64_WFxTrap _ EL3` ends in `AArch64_TakeException EL3 rec _
0` with this record. -/
def EL3WfxTrap (r : Regs) (rec : ExceptionRecord) : Prop :=
  rec.exceptype = .Exception_WFxTrap ∧ SimdAccess.hasEL3 r = true ∧
    (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get r) = 1#1 ∨ _get_SCR_EL3_Type_TWI
        (Register.SCR_EL3.get r) = 1#1)

/-- The EL3 PAC trap (decision 128): EL3 implemented, a PAC trap record, and `SCR_EL3.API = 0`.
`TrapPACUse EL3` ends in `AArch64_TakeException EL3 rec _ 0` with this record
(`pacTrap_handoff`). -/
def EL3PacTrap (r : Regs) (rec : ExceptionRecord) : Prop :=
  rec.exceptype = .Exception_PACTrap ∧ SimdAccess.hasEL3 r = true ∧
    _get_SCR_EL3_Type_API (Register.SCR_EL3.get r) = 0#1

/-- The EL3 traps reached from the `userSys` / hint routes (boss: internal assembly, boss-signed),
beside `S3El3Traps.EL3TrapCall` (modsys): the EL0 FP gate's EL3 branch
(`AArch64_SystemAccessTrap 3 7` under `CPTR_EL3.TFP`, `SysTable.fpTrap3`; pipeline `FpEl3Trap`)
and the WFx and PAC traps to EL3 (decision 128; pipeline `WfxEl3Trap`, `PacEl3Trap`), with the
entry-kind side conditions of `EL3TrapCall`'s `takeException` clause. -/
def EL3RouteTrap (u : IsaWitness.Std.State) : Exc → Prop
  | .systemAccessTrap el ec => el = 3#2 ∧ ec = 7 ∧ SysTable.fpTrap3 u.regs = true
  | .takeException el rec _ _ =>
      el = 3#2 ∧ (EL3WfxTrap u.regs rec ∨ EL3PacTrap u.regs rec) ∧ EntryLivenessKindExt
          rec.exceptype ∧
      rec.pavalid = false ∧
      Exception.reportsFar rec.exceptype = false ∧ (ExceptionClass.ofException
          rec.exceptype).writesFar = false
  | _ => False

/-- All EL3 trap calls `PartTaken` admits: `EL3TrapCall` (vector / AS0 / exc-route FP) or
`EL3RouteTrap` (userSys FP, WFx and PAC trap to EL3, decision 128). -/
def EL3TrapCallR (u : IsaWitness.Std.State) (e : Exc) : Prop := EL3TrapCall u e ∨ EL3RouteTrap u e

/-- The signed IMPDEF scope (`S3HypBase.noImpDefSys`), as a call-argument fact: the encoding is
outside `op0 ∈ {01, 11}, CRn ∈ {1011, 1111}` (decision 109 D1). -/
def SysImpOut (op0 crn : Int) : Prop :=
  ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
    (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false

/-- Call-argument scope of the non-terminal `.sys` calls (decision 109 D1): SYS/SYSL have `op0 =
0b01` and `0 ≤ t ≤ 31`, and the SYS / SYSL / SYSP calls are outside the IMPLEMENTATION DEFINED
space (`SysImpOut`). That is NOT guaranteed by the decoder or the access check: `op0 = 0b01`,
`CRn = C11 / C15` reaches these calls, so the land theorem takes it as run scope (`SysImpScope`,
decision 173). The terminal `MRS` / `MSR` calls (`.read` / `.write`) have `0 ≤ t ≤ 31` (decision
143: the form passes `rt.toNat`, `rt : BitVec 5`). -/
def SysScope : SysOp → Prop
  | .instr op0 _ crn _ _ t => integer_subrange op0 1 0 = 0b01#2 ∧ (0 ≤ t ∧ t ≤ 31) ∧ SysImpOut op0
      crn
  | .instrR op0 _ crn _ _ t => integer_subrange op0 1 0 = 0b01#2 ∧ (0 ≤ t ∧ t ≤ 31) ∧ SysImpOut op0
      crn
  | .instr128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | .read128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | .write128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | .read _ _ _ _ _ t => 0 ≤ t ∧ t ≤ 31
  | .write _ _ _ _ _ t => 0 ≤ t ∧ t ≤ 31
  | _ => True

/-- NEW (D682): the SIMD store-release access descriptor: ASIMD, release only (no acquire), not
exclusive, not limited-ordered, not non-temporal (v10 `Cycle/Proof/S3WriteV2.SimdRelease`). -/
def SimdRelease (a : AccessDescriptor) : Prop :=
  a.acctype = .AccessType_ASIMD ∧ a.relsc = true ∧ a.acqsc = false ∧
  a.acqpc = false ∧ a.exclusive = false ∧ a.limitedordered = false ∧ a.nontemporal = false

/-- NEW (SPRINT-90): copies of the two Forms register predicates `PartTakenQ` names (v10
`Forms.System.HaltControl.{edscr, hde}`, `Forms.System.DsbBody.inTransaction`),
under Cycle names until
Forms [F] exports them. -/
def callEdscr (r : Regs) : BitVec 32 :=
  Sail.BitVec.updateSubrange (Register._EDSCR.get r) 30 29
    (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)

def callHde (r : Regs) : Bool := _get_EDSCR_Type_HDE (callEdscr r) != 0#1

def callInTransaction (r : Regs) : Bool := featureAt r .FEAT_TME && (r.TSTATE.depth >b 0)

/-- Canonical pure Q-side call-argument predicate for `PartTaken` (targeted by `ct-1` `S3Census`
field 6: `CallArgs PartTakenQ (fun _ => True)`). Contains only pure Q-side shape/guard facts (no
state invariants such as `InScope`, `MemPremises`, `BigEndian`, or backing). Every clause is
discharged inside L1 by the census (decisions 106, 109, 112, 115); none is a hypothesis of
`s3_partTaken_final`. -/
@[expose] def PartTakenQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, u, .exc e => ExcCallPremise u e ∨ EL3TrapCallR u e
  | _, u, .mem (.read _ n acc) =>
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧ acc.write = false ∧ acc.read
        = true ∧
    acc.atomicop = false ∧ acc.rcw = false ∧
    (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss =
        SecurityState.SS_NonSecure) ∧ (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional =
            false) ∧
    acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
    acc.a32lsmd = false ∧ (acc.exclusive = true → acc.acctype = .AccessType_GPR)
  | _, u, .mem (.readP _ n acc pair) =>
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (pair = true → n = 8 ∨ n = 16) ∧
    Mem.Store.DataLoadAcc acc ∧
    (acc.acctype = .AccessType_GPR → (acc.acqsc || acc.acqpc || acc.relsc) = false) ∧
    (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss =
        SecurityState.SS_NonSecure) ∧ (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional =
            false) ∧
    acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
    acc.a32lsmd = false
  | _, u, .mem (.write _ n acc _) =>
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss =
        SecurityState.SS_NonSecure) ∧
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
    (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) ∧ acc.nonfault = false ∧
        acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
    acc.write = true ∧ acc.read = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
    (acc.exclusive = true → acc.acctype = .AccessType_GPR) ∧
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → acc.acctype = .AccessType_GPR ∨ SimdRelease acc)
  | _, u, .mem (.writeP _ n acc pair _) =>
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss =
        SecurityState.SS_NonSecure) ∧
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
    (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) ∧ acc.nonfault = false ∧
        acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
    acc.write = true ∧ acc.read = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
    (acc.exclusive = true → acc.acctype = .AccessType_GPR) ∧
    (pair = true → n = 8 ∨ n = 16) ∧
    (pair = true → acc.acctype = .AccessType_GPR ∧ acc.exclusive = false) ∧
    (acc.exclusive = false → acc.acqsc = false ∧ acc.acqpc = false ∧ acc.relsc = false) ∧
    (acc.exclusive = true → pair = false) ∧
    pair = true
  | _, _, .mem (.writePO _ _ _ _ _ _) => False
  | _, u, .mem (@Mem.Call.atomic k _ _ _ acc) =>
    acc.el = u.regs.PSTATE.EL ∧ acc.ss = Mem.security0 u.regs ∧
    acc.acctype = AccessType.AccessType_GPR ∧
    acc.transactional = Mem.tmeFlag u.regs ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
    acc.atomicop = true ∧ acc.rcw = false ∧
    (∃ n, k = 8 * n ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)) ∧
    acc.read = true ∧ acc.write = true ∧ acc.exclusive = false
  | _, _, .mem (.setExclusive _ size) =>
    size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16
  | _, _, .mem (.exclusivePass _ size) =>
    size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16
  | _, u, .mem (.gcsPush _) => gcsPushAt u.regs = true
  | _, u, .mem (.gcsPop _ _) => gcsPushAt u.regs = true
  | _, _, .mem (.atomicRCW _ _ _ _) => False
  | _, _, .mem (.tagRead _ _) => False
  | _, _, .mem (.tagWrite _ _ _) => False
  | _, u, .mem (.load64B _ _) => featureAt u.regs .FEAT_LS64 = true
  | _, u, .mem (.store64B _ _ _) => featureAt u.regs .FEAT_LS64 = true
  | _, u, .mem (.store64BRet _ _ _) =>
    featureAt u.regs .FEAT_LS64_V = true ∨ featureAt u.regs .FEAT_LS64_ACCDATA = true
  | _, u, .sys (.writePState f _) =>
    f ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true
  | _, _, .sys op => SysScope op
  | _, _, .userSys (.hint op) => op ≠ .SystemHintOp_WFET ∧ op ≠ .SystemHintOp_WFIT
  | _, _, .userSys (.write r _) => r.writable = true
  | _, u, .userSys (.msrImm _ _ _ f _) =>
    f ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true
  -- Decision 245 (supersedes decision 124 for DC ZVA): admitted; its leaf is Gap 11's DC ZVA
  -- residual.
  | _, _, .userSys (.dcZva _) => True
  | _, u, .debug (.changeState _) => haltedAt u.regs = true
  | _, u, .debug .haltInstruction => callHde u.regs = true
  | _, u, .failDsbTransaction => callInTransaction u.regs = true
  | _, u, .profile (.speSetDataVA _) => Register.SPESampleInFlight.get u.regs = true
  | _, u, .profile (.speSampleExtendedLoadStore _ _ _ _) => Register.SPESampleInFlight.get u.regs =
      true
  | _, u, .query q => LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs
  | _, _, .defect _ => False
  | _, _, _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3CallArgsAuto.lean (old tree; missing from the refset
-- closure)
namespace IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess IsaWitness.Std.Exception

/-- Exception level a trap may target on its path: EL1, or EL2 with EL2 enabled. -/
public def TargetOK (r : Regs) (el : BitVec 2) : Prop := el = 1#2 ∨ (el = 2#2 ∧ el2At r = true)

/-- The kinds the (widened) entry transports take (l6-2's `EntryLivenessKindExt`, main bed68c58). -/
public def KindOK (k : Exception) : Prop :=
  IsaWitness.Std.Exception.EntryLivenessKind k ∨ k = .Exception_SVEAccessTrap ∨ k =
      .Exception_SMEAccessTrap ∨
    k = .Exception_LDST64BTrap

/-- **Per-exception argument condition**: `PartTakenQ`'s exception clause in the program's own
vocabulary (`el2At`), with the EL3 trap residue (`S3El3Traps.EL3TrapCall`) as explicit
disjuncts. -/
public def ExcOK (r : Regs) : Exc → Prop
  | .fpAccessTrap el => TargetOK r el ∨ (el = 3#2 ∧ (hasEL3 r && el3TrapEnabled r) = true)
  | .systemAccessTrap el ec => (ec = 0 ∨ ec = 7 ∨ ec = 24) ∧ TargetOK r el
  | .takeException el rec _ _ =>
      (TargetOK r el ∨ (el = 3#2 ∧ EL3VecTrap r) ∨ (el = 3#2 ∧ EL3As0Trap r)) ∧ KindOK rec.exceptype
          ∧ rec.pavalid = false ∧
        Exception.reportsFar rec.exceptype = false ∧ (ExceptionClass.ofException
            rec.exceptype).writesFar = false
  | .alignmentAbort _ acc => acc.ls64 = false ∧ (acc.acctype == .AccessType_IFETCH) = false
  | _ => True

/-- **The census call condition**: `PartTakenQ` itself on every call but an exception, where it is
`ExcOK` (the program's own vocabulary, which `excOK_partTaken` lifts). One definition, so the
census and `PartTakenQ` cannot drift (cleanup 1.4). -/
public def ExcArgsOK : ∀ {α : Type}, State → Call α → Prop
  | _, s, .exc e => ExcOK s.regs e
  -- NEW (D689): a modelled model defect is out of the census (decision 167; S3 Hyp `noLdxpDefect`).
  | _, _, .defect _ => True
  | _, s, c => PartTakenQ s c

end IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
