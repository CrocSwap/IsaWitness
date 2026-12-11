/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.Entry

@[expose] public section

/-!
# Exception return, IRQ entry, synchronous aborts, syndromes (statements, v0)

* E4: `AArch64_ExceptionReturn new_pc spsr` (and the `ERET` instruction body) restores PSTATE from the SPSR
  and branches to the return address; the legal AArch64 return and the illegal return are separate cases.
* E3: an IRQ taken at an instruction boundary is `AArch64_TakeException` at the routed level, return
  address `ThisInstrAddr`, offset `0x80`, with the IRQ syndrome.
* E2: a data or instruction abort is `AArch64_TakeException` at the routed level, return address
  `ThisInstrAddr`, offset 0, with the model's abort syndrome. Draws whose values are overwritten before use
  only advance the choice counters.
* E5: the ESR fields for the user-reachable causes.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-! ## E4 exception return -/

/-- Query results for a return. -/
structure EretQ where
  illegal : Bool
  /-- `DebugExceptionReturnSS spsr`. -/
  ss : BitVec 1
  bti : Bool
  ssbs : Bool
  uao : Bool
  dit : Bool
  mte : Bool
  gcs : Bool
  pan : Bool
  nmi : Bool
  /-- `AArch64_BranchAddr new_pc` at the level returned to. -/
  pc : BitVec 64

/-- Draws on the illegal-return path (SSBS, BTYPE, UAO, DIT, TCO are UNKNOWN there). -/
structure EretDraws where
  ssbs : BitVec 1
  btype : BitVec 2
  uao : BitVec 1
  dit : BitVec 1
  tco : BitVec 1

/-- PSTATE after a return to AArch64 (`spsr[4] = 0`), in the model's update order. -/
def eretPState (q : EretQ) (d : EretDraws) (spsr : BitVec 64) (p : ProcState) : ProcState :=
  let p := { p with SS := q.ss }
  let p := if q.illegal then
      let p := { p with IL := 1#1 }
      let p := if q.ssbs then { p with SSBS := d.ssbs } else p
      let p := if q.bti then { p with BTYPE := d.btype } else p
      let p := if q.uao then { p with UAO := d.uao } else p
      let p := if q.dit then { p with DIT := d.dit } else p
      if q.mte then { p with TCO := d.tco } else p
    else
      let p := { p with IL := spsr.extractLsb' 20 1 }
      let p := { p with nRW := 0#1 }
      let p := { p with EL := spsr.extractLsb' 2 2 }
      let p := { p with SP := spsr.extractLsb' 0 1 }
      let p := if q.bti then { p with BTYPE := spsr.extractLsb' 10 2 } else p
      let p := if q.ssbs then { p with SSBS := spsr.extractLsb' 12 1 } else p
      let p := if q.uao then { p with UAO := spsr.extractLsb' 23 1 } else p
      let p := if q.dit then { p with DIT := spsr.extractLsb' 24 1 } else p
      let p := if q.mte then { p with TCO := spsr.extractLsb' 25 1 } else p
      if q.gcs then { p with EXLOCK := spsr.extractLsb' 34 1 } else p
  let p := { p with N := spsr.extractLsb' 31 1 }
  let p := { p with Z := spsr.extractLsb' 30 1 }
  let p := { p with C := spsr.extractLsb' 29 1 }
  let p := { p with V := spsr.extractLsb' 28 1 }
  let p := if q.pan then { p with PAN := spsr.extractLsb' 22 1 } else p
  let p := if q.nmi then { p with ALLINT := spsr.extractLsb' 13 1 } else p
  let p := { p with D := spsr.extractLsb' 9 1 }
  let p := { p with A := spsr.extractLsb' 8 1 }
  let p := { p with I := spsr.extractLsb' 7 1 }
  { p with F := spsr.extractLsb' 6 1 }

/-- The ordinary-return context, all model queries at the pre-state. -/
structure EretCtx (spsr : BitVec 64) (s : State) : Prop where
  fromA64 : s.regs.PSTATE.nRW = 0#1
  el_ne0 : s.regs.PSTATE.EL ≠ 0#2
  toA64 : spsr.getLsbD 4 = false
  noTx : Query (HaveTME ()) s false ∨ s.regs.TSTATE.depth = 0
  noIesb : Query (HaveIESB ()) s false ∨
    ∃ v, QueryD (SCTLR_read s.regs.PSTATE.EL) s v ∧ _get_SCTLRType_IESB v = 0#1 ∧
      Query (HaveDoubleFaultExt ()) s false
  /-- The security state is well defined. The catch-check premise is `EretCatchQuiet`, over the returned states. -/
  secState : ∃ ss, QueryD (SecurityStateAtEL s.regs.PSTATE.EL) s ss

/-- The register locations a return may change, besides the sub-effect footprint `sub`
(`BRBEExceptionReturn`). -/
def eretFootprint (sub : Footprint) : Footprint :=
  [.field ._PC, .field .«__BranchTaken», .field .ShouldAdvanceSS, .nzcv] ++
  ([PField.SS, .IL, .nRW, .EL, .SP, .BTYPE, .SSBS, .UAO, .DIT, .TCO, .EXLOCK, .PAN, .ALLINT, .D, .A, .I, .F].map
    .pstate) ++ sub

/-- **Catch quiet on return (configuration only).** No exception catch is configured (`CatchQuiet`), and the security
state of the current level is well defined at every state that differs from `s` only in the return's own write set
(`CheckExceptionCatch` reads `SecurityStateAtEL` of the returned level). L1 statement change (2026-12-04). -/
def EretCatchQuiet (brbe : Footprint) (stepLoc : Loc) (s : State) : Prop :=
  CatchQuiet s ∧ ∀ t : State, (eretFootprint (stepLoc :: brbe)).restore s.regs t.regs = s.regs →
    ∃ ss, QueryD (SecurityStateAtEL t.regs.PSTATE.EL) t ss

/-- **E4 (statement).** The return receipt. `__InstructionStep` is a model-internal latch, also listed. -/
def ExceptionReturnReceipt (brbe : Footprint) (stepLoc : Loc) : Prop :=
  ∀ (new_pc spsr : BitVec 64) (s : State), EretCtx spsr s → EretCatchQuiet brbe stepLoc s →
    ∃ (q : EretQ) (d : EretDraws) (t : State),
      QueryD (IllegalExceptionReturn spsr) s q.illegal ∧
      QueryD (DebugExceptionReturnSS spsr) s q.ss ∧
      AArch64_ExceptionReturn new_pc spsr s = .ok () t ∧
      t.regs.PSTATE = eretPState q d spsr s.regs.PSTATE ∧
      t.regs._PC = q.pc ∧
      (eretFootprint (stepLoc :: brbe)).restore s.regs t.regs = s.regs ∧
      t.mem = s.mem ∧ t.tags = s.tags

/-- **E4' (statement).** The `ERET` body without pointer authentication, when no ERET trap is taken, is the
return to `ELR_ELx` with `SPSR_ELx` of the current level (`return_exception` only records an event). -/
def EretBody : Prop :=
  ∀ (s : State), Query (AArch64_CheckForERetTrap false false) s () →
    ∃ s', (execute_aarch64_instrs_branch_unconditional_eret false false) s =
      AArch64_ExceptionReturn (s.regs.bank_BitVec_64 (elrOf s.regs.PSTATE.EL))
        (s.regs.bank_BitVec_64 (spsrOf s.regs.PSTATE.EL)) s' ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags

/-! ## E3 IRQ entry -/

/-- Routing of a physical IRQ, as the model computes it from SCR_EL3.IRQ, EL2Enabled, HCR_EL2.{TGE, IMO}. -/
def irqTarget (haveEL3 scrIrq el2En tge imo : Bool) (cur : BitVec 2) : BitVec 2 :=
  if haveEL3 && scrIrq then 3#2
  else if cur == 2#2 || ((cur == 0#2 || cur == 1#2) && el2En && (tge || imo)) then 2#2
  else if cur == 0#2 then 1#2 else cur

/-- **E3 (statement).** Taking a physical IRQ is exception entry at the routed level, with return address
`ThisInstrAddr` (the next instruction to execute: the interrupted instruction did not run), offset `0x80`,
and the IRQ syndrome (no ESR / FAR write: see E1). -/
def IrqEntry : Prop :=
  ∀ (s : State) (haveEL3 scrIrq el2En tge imo : Bool),
    Query (HaveEL 3#2) s haveEL3 → (Register.SCR_EL3.get s.regs).getLsbD 1 = scrIrq →
    Query (EL2Enabled ()) s el2En →
    (Register.HCR_EL2.get s.regs).getLsbD 27 = tge → (Register.HCR_EL2.get s.regs).getLsbD 4 = imo →
    ∃ (rec : ExceptionRecord) (s' : State),
      rec.exceptype = .Exception_IRQ ∧ s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags ∧
      AArch64_TakePhysicalIRQException () s =
        AArch64_TakeException (irqTarget haveEL3 scrIrq el2En tge imo s.regs.PSTATE.EL) rec
          s.regs._PC 0x80 s'

/-! ## E2 synchronous aborts -/

/-- **E2 (statement).** A data abort that is neither external, a GPC fault nor NV2, taken from EL0 or EL1,
is exception entry at EL2 when EL2 is enabled and (HCR_EL2.TGE or the fault is stage 2), else at EL1; return
address `ThisInstrAddr`, offset 0, and the record `AArch64_AbortSyndrome Exception_DataAbort fault va el`.
The model's `take_exception` event is the only other effect before entry. Instruction aborts: the same with
`AArch64_InstructionAbort` and `Exception_InstructionAbort`. -/
def DataAbortEntry : Prop :=
  ∀ (va : BitVec 64) (fault : FaultRecord) (s : State) (el : BitVec 2),
    Query (IsExternalAbort__1 fault) s false → fault.gpcf.gpf = .GPCF_None →
    (s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2) →
    Query (HaveNV2Ext ()) s false →
    (∃ el2En s2, Query (EL2Enabled ()) s el2En ∧ Query (IsSecondStage fault) s s2 ∧
      el = if el2En && ((Register.HCR_EL2.get s.regs).getLsbD 27 || s2) then 2#2 else 1#2) →
    ∃ (rec : ExceptionRecord) (s' : State),
      Query (AArch64_AbortSyndrome .Exception_DataAbort fault va el) s rec ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags ∧
      AArch64_DataAbort va fault s = AArch64_TakeException el rec s.regs._PC 0 s'

/-! ## E5 syndromes -/

/-- The ESR exception class of a user-reachable cause taken from EL0 (lower level) to AArch64. -/
def ecLower : Exception → Option Nat
  | .Exception_Uncategorized => some 0x00
  | .Exception_AdvSIMDFPAccessTrap => some 0x07
  | .Exception_BranchTarget => some 0x0D
  | .Exception_IllegalState => some 0x0E
  | .Exception_SupervisorCall => some 0x15
  | .Exception_SystemRegisterTrap => some 0x18
  | .Exception_SVEAccessTrap => some 0x19
  | .Exception_InstructionAbort => some 0x20
  | .Exception_PCAlignment => some 0x22
  | .Exception_DataAbort => some 0x24
  | .Exception_SPAlignment => some 0x26
  | .Exception_FPTrappedException => some 0x2C
  | .Exception_SoftwareBreakpoint => some 0x3C
  | _ => none

/-- **E5 (statement).** For an AArch64 target above the current level, `AArch64_ExceptionClass` gives the
table's class, and IL = 1 (32-bit instruction) for the instruction-generated causes. -/
def ExceptionClassLower : Prop :=
  ∀ (e : Exception) (ec : Nat) (el : BitVec 2) (s : State), ecLower e = some ec →
    s.regs.PSTATE.EL.toNat < el.toNat → s.regs.PSTATE.nRW = 0#1 →
    ∃ il, Query (AArch64_ExceptionClass e el) s ((ec : Int), il)

/-- **E5' (statement).** The SVC syndrome: ISS = imm16 zero-extended; return address PC + 4. The model runs
`SSAdvance` first, so software step must be disabled (`MDSCR_EL1.SS = 0`) for the registers to be unchanged
before entry. -/
def SvcSyndrome : Prop :=
  ∀ (imm : BitVec 16) (s : State), s.regs.PSTATE.nRW = 0#1 → (Register.MDSCR_EL1.get s.regs).getLsbD 0 = false →
    ∃ (rec : ExceptionRecord) (s' : State),
    rec.exceptype = .Exception_SupervisorCall ∧ rec.syndrome = imm.zeroExtend 25 ∧
    s'.regs = s.regs ∧ s'.mem = s.mem ∧
    ∃ el, AArch64_CallSupervisor imm s = AArch64_TakeException el rec (s.regs._PC + 4) 0 s'

end IsaWitness.Std.Exception
