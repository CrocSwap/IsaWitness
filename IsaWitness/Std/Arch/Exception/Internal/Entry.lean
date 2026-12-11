/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema

public section

/-!
# Exception entry (statements, v0)

`AArch64_TakeException el rec ret off`, the model's single AArch64 exception-entry function, stated as a
receipt: the run ends in the architectural outcome `Error_ExceptionTaken`, and the final state is given
exactly. Each register written, with its value, is either a function of the pre-state or the result of a
model query named in `EntryQ` (tied to the model by `EntryQ.Reads`). Everything outside `entryFootprint el`
is unchanged. Memory and tags are unchanged.

Model draws are named in `EntryDraws` and never dropped. `zeroBtype` decides SPSR.BTYPE for exception types
outside the model's zeroing list; `farUnknown` is the UNKNOWN FAR value written for non-abort exceptions;
`hpfarUnknown` is the UNKNOWN HPFAR.FIPA value written on entry to EL2 without a valid IPA.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-! ## Banked registers per target exception level -/

/-- `ELR_ELx`, `SPSR_ELx`, `ESR_ELx`, `FAR_ELx`, `VBAR_ELx` for a target level 1, 2 or 3. -/
@[expose] def elrOf : BitVec 2 → Bank_BitVec_64
  | 1 => .ELR_EL1 | 2 => .ELR_EL2 | _ => .ELR_EL3
@[expose] def spsrOf : BitVec 2 → Bank_BitVec_64
  | 1 => .SPSR_EL1 | 2 => .SPSR_EL2 | _ => .SPSR_EL3
@[expose] def esrOf : BitVec 2 → Bank_BitVec_64
  | 1 => .ESR_EL1 | 2 => .ESR_EL2 | _ => .ESR_EL3
def farOf : BitVec 2 → Bank_BitVec_64
  | 1 => .FAR_EL1 | 2 => .FAR_EL2 | _ => .FAR_EL3
def vbarOf : BitVec 2 → Bank_BitVec_64
  | 1 => .VBAR_EL1 | 2 => .VBAR_EL2 | _ => .VBAR_EL3

/-! ## Context: Sail predicates under which entry is the ordinary (non-debug, non-transactional) path -/

/-- `x` runs at `s`, returns `v`, and leaves the state unchanged (a pure model query). -/
@[expose] def Query {α : Type} (x : SailM α) (s : State) (v : α) : Prop := x s = .ok v s

/-- `x` runs at `s` and returns `v`, changing at most the choice counters (a query with draws). -/
@[expose] def QueryD {α : Type} (x : SailM α) (s : State) (v : α) : Prop :=
  ∃ t : State, x s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events

/-- The ordinary-entry context. Every clause is a model query result. -/
structure EntryCtx (el : BitVec 2) (s : State) : Prop where
  /-- Sail's own entry assertion: the target exists, is AArch64, and is not below the current level. -/
  haveEL : Query (HaveEL el) s true
  targetA64 : QueryD (ELUsingAArch32 el) s false
  notBelow : s.regs.PSTATE.EL.toNat ≤ el.toNat
  el_ne0 : el ≠ 0#2
  /-- Taken from AArch64 state. -/
  fromA64 : s.regs.PSTATE.nRW = 0#1
  /-- Not in Debug state (debug-state entry is a separate function). -/
  notHalted : Query (Halted ()) s false
  /-- No transaction in progress (otherwise the transaction fails first). -/
  noTx : Query (HaveTME ()) s false ∨ s.regs.TSTATE.depth = 0
  /-- No implicit error synchronization barrier at entry (otherwise a pending SError may be taken first). -/
  noIesb : Query (HaveIESB ()) s false ∨
    ∃ v, QueryD (SCTLR_read el) s v ∧ _get_SCTLRType_IESB v = 0#1 ∧ Query (HaveDoubleFaultExt ()) s false
  /-- The security state of the target level is well defined (the model raises `Unreachable` on reserved
  SCR_EL3.{NSE, NS}). The catch-check premise is `CatchQuiet`, stated over the entered states. -/
  secState : ∃ ss, QueryD (SecurityStateAtEL el) s ss

/-! ## Query results the receipt is stated in -/

/-- Results of the model's own feature and configuration queries made during entry. -/
structure EntryQ where
  /-- `GetPSRFromPSTATE .AArch64_NonDebugState 64` at the pre-state. -/
  psr : BitVec 64
  /-- SPSR.M[3:2] := 0b10 adjustment for EL1-to-EL1 entry under nested virtualization. -/
  nvAdj : Bool
  /-- Feature queries. -/
  bti : Bool
  pan : Bool
  uao : Bool
  ssbs : Bool
  mte : Bool
  nmi : Bool
  gcs : Bool
  /-- `GetCurrentEXLOCKEN ()` (consulted only for same-level entry with GCS). -/
  exlocken : Bool
  /-- The lower level uses AArch32 (consulted only when `el` is above the current level). -/
  lower32 : Bool
  /-- PAN is set on entry: `panCond` at `entryView`. -/
  panSet : Bool
  /-- `SCTLR_ELx` of the target level (DSSBS, SPINTMASK). -/
  sctlr : BitVec 64
  /-- `VBAR_ELx` of the target level. -/
  vbar : BitVec 64
  /-- `AArch64_BranchAddr` of the vector at the target level (top-byte handling). -/
  pc : BitVec 64
  /-- `AArch64_ExceptionClass (entryExc el rec nv2).exceptype el`: the class and IL bit. -/
  ec : Int
  il : BitVec 1
  /-- `HaveNV2Ext ()` (the NV2 data-abort adjustment at EL3). -/
  nv2 : Bool

/-- The record `ReportException` sees: entry to EL3 reports an `NV2DataAbort` as a `DataAbort` when FEAT_NV2 is
implemented. L1 statement change (2026-12-04, approved by boss): the class in `EntryQ.Reads` is that of this record. -/
@[expose] def entryExc (el : BitVec 2) (rec : ExceptionRecord) (nv2 : Bool) : ExceptionRecord :=
  if nv2 && rec.exceptype == .Exception_NV2DataAbort && el == 3#2 then { rec with exceptype := .Exception_DataAbort }
  else rec

/-- Model draws whose values reach the receipt. -/
structure EntryDraws where
  zeroBtype : Bool
  farUnknown : BitVec 64
  hpfarUnknown : BitVec 44

/-- The exception types which preserve the saved BTYPE without consulting ZEROBTYPE.
The frozen `spsrBlock` selects `false` for these types (2026-12-04 statement correction). -/
@[expose] def btypePreservedList (e : Exception) : Bool :=
  e == .Exception_SError || e == .Exception_IRQ || e == .Exception_FIQ || e == .Exception_SoftwareStep ||
  e == .Exception_PCAlignment || e == .Exception_InstructionAbort || e == .Exception_Breakpoint ||
  e == .Exception_VectorCatch || e == .Exception_SoftwareBreakpoint || e == .Exception_IllegalState ||
  e == .Exception_BranchTarget

/-- Exception types that report FAR (others write an UNKNOWN FAR). -/
def reportsFar (e : Exception) : Bool :=
  e == .Exception_InstructionAbort || e == .Exception_PCAlignment || e == .Exception_DataAbort ||
  e == .Exception_NV2DataAbort || e == .Exception_NV2Watchpoint || e == .Exception_GPC || e == .Exception_Watchpoint

/-- The vector offset added to `off`. -/
@[expose] def vectorOffset (el : BitVec 2) (p : ProcState) (lower32 : Bool) (off : Int) : Int :=
  if p.EL.toNat < el.toNat then off + (if lower32 then 0x600 else 0x400)
  else if p.SP = 1#1 then off + 0x200 else off

/-- The vector address (before top-byte handling). -/
@[expose] def vectorAddr (q : EntryQ) (el : BitVec 2) (p : ProcState) (off : Int) : BitVec 64 :=
  BitVec.setWidth 64 (q.vbar.extractLsb' 11 53 ++ BitVec.ofInt 11 (vectorOffset el p q.lower32 off))

/-- The SPSR value written. -/
@[expose] def entrySpsr (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws) : BitVec 64 :=
  let v := if q.nvAdj then Sail.BitVec.updateSubrange q.psr 3 2 0b10#2 else q.psr
  if q.bti && (!btypePreservedList rec.exceptype && d.zeroBtype) then Sail.BitVec.updateSubrange v 11 10 0b00#2 else v

/-- The PSTATE after entry, in the model's update order. -/
@[expose] def entryPState (q : EntryQ) (el : BitVec 2) (p : ProcState) : ProcState :=
  let p := if q.gcs then { p with EXLOCK := if p.EL == el && q.exlocken then 1#1 else 0#1 } else p
  let p := { p with EL := el, nRW := 0#1, SP := 1#1, SS := 0#1 }
  let p := if q.nmi then { p with ALLINT := ~~~(_get_SCTLRType_SPINTMASK q.sctlr) } else p
  let p := { p with D := 1#1, A := 1#1, I := 1#1, F := 1#1, IL := 0#1 }
  let p := if q.panSet then { p with PAN := 1#1 } else p
  let p := if q.uao then { p with UAO := 0#1 } else p
  let p := if q.bti then { p with BTYPE := 0#2 } else p
  let p := if q.ssbs then { p with SSBS := _get_SCTLRType_DSSBS q.sctlr } else p
  if q.mte then { p with TCO := 1#1 } else p

/-- The ESR value written (`ReportException`): ISS2, EC, IL, ISS. -/
@[expose] def esrValue (q : EntryQ) (rec : ExceptionRecord) : BitVec 64 :=
  let il := if (q.ec == 0x24 || q.ec == 0x25) && rec.syndrome.getLsbD 24 == false then 1#1 else q.il
  BitVec.setWidth 64 (0#8 ++ rec.syndrome2 ++ BitVec.ofInt 6 q.ec ++ il ++ rec.syndrome)

/-- IRQ and FIQ entry skip `ReportException`. -/
@[expose] def reports (rec : ExceptionRecord) : Bool :=
  !(rec.exceptype == .Exception_IRQ || rec.exceptype == .Exception_FIQ)

/-- The register locations entry may change at target `el`: the banked ELR / SPSR / ESR / FAR, HPFAR_EL2, the
physical fault address registers PFAR_EL1 / PFAR_EL2 / MFAR_EL3 (written by `ReportException` when the record
has a valid PA),
PSTATE (non-NZCV fields), PC, branch bookkeeping, and the sub-effect footprints below. -/
def entryFootprint (el : BitVec 2) (sub : Footprint) : Footprint :=
  [.bBitVec_64 (elrOf el), .bBitVec_64 (spsrOf el), .bBitVec_64 (esrOf el), .bBitVec_64 (farOf el),
   .bBitVec_64 .HPFAR_EL2, .bBitVec_64 .PFAR_EL1, .bBitVec_64 .PFAR_EL2, .bBitVec_64 .MFAR_EL3, .field ._PC, .field .«__BranchTaken», .field .BTypeNext] ++
  ([PField.EXLOCK, .EL, .nRW, .SP, .SS, .ALLINT, .D, .A, .I, .F, .IL, .PAN, .UAO, .BTYPE, .SSBS, .TCO].map .pstate) ++
  sub

/-- Sub-effect footprints, each the exact write set of one model sub-function reached by entry:
`MaybeZeroSVEUppers el` (Z / P / FFR upper bits), `BRBEException` (branch record buffer), `SPEBranch`
(statistical profiling). Each is computed mechanically from the model and stated with its own lemma. -/
structure SubFootprints where
  sve : Footprint
  brbe : Footprint
  spe : Footprint
  /-- The low 128 bits of every Z register (the AArch64 V registers) are kept by `MaybeZeroSVEUppers`. -/
  sve_keeps_v : ∀ (el : BitVec 2) (s t : State), MaybeZeroSVEUppers el s = .ok () t →
    ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128

/-- **Catch quiet (configuration only).** No exception catch is configured: `OSECCR_EL1[31:0] = 0`. The catch
check after the vector branch (`CheckExceptionCatch`) reads its controls through `EDECCR_read`, which returns
`OSECCR_EL1[31:0]`; with every catch bit zero it neither halts nor writes `EDESR`, whatever `HaltingAllowed`
returns, so the premise does not depend on the external debug signals (DBGEN). Entry never writes OSECCR_EL1, so
the pre-state value is the value the check reads. L1 statement change (2026-12-04, boss / hw-1): replaces the
earlier `HaltingAllowed` form. -/
@[expose] def CatchQuiet (s : State) : Prop :=
  (s.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32

/-! ## Entry-time model conditions (model text, verbatim sub-expressions of `AArch64_TakeException`) -/

/-- `lower_32` in the vector-offset step: the register width of the level entry comes from (consulted only when
`el` is above the current level). -/
@[expose] noncomputable def lowerUsing32 (target_el : BitVec 2) : SailM Bool := (( do
          if ((target_el == EL3) : Bool)
          then
            (do
              let w__23 ← (( do (EL2Enabled ()) ) : SailM Bool )
              if (w__23 : Bool)
              then
                (do
                  (ELUsingAArch32 EL2))
              else
                (do
                  (ELUsingAArch32 EL1)))
          else
            (do
              let w__29 ← (( do
                (pure ((← do
                      if ((← do
                           (IsInHost ())) : Bool)
                      then
                        (do
                          let w__27 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                          (pure (((w__27.EL == EL0) : Bool))))
                      else (pure false)) && ((target_el == EL2) : Bool))) ) : SailM Bool )
              if (w__29 : Bool)
              then
                (do
                  (ELUsingAArch32 EL0))
              else
                (do
                  (ELUsingAArch32 (BitVec.subInt target_el 1)))) ) : SailM Bool )

/-- The SPSR.M[3:2] := 0b10 adjustment condition (EL1-to-EL1 entry under nested virtualization). -/
@[expose] noncomputable def nvAdjCond (target_el : BitVec 2) : SailM Bool := do
  let w__36 ← (( do
    if ((← do
         (pure ((← do
               let w__33 ← (( do readReg Register.PSTATE ) : SailM ProcState )
               (pure (((w__33.EL == EL1) : Bool)))) && ((target_el == EL1) : Bool)))) : Bool)
    then
      (do
        (EL2Enabled ()))
    else (pure false) ) : SailM Bool )
  if (w__36 : Bool)
  then
    (do
        let w__45 ← (( do
          if ((← do
               (HaveNV2Ext ())) : Bool)
          then
            (do
              if ((← do
                   let w__38 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   let w__39 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   let w__40 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure (((((_get_HCR_EL2_Type_NV w__38) +++ ((_get_HCR_EL2_Type_NV1 w__39) +++ (_get_HCR_EL2_Type_NV2
                             w__40))) == 0b100#3) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__41 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  let w__42 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  let w__43 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure (((((_get_HCR_EL2_Type_NV w__41) +++ ((_get_HCR_EL2_Type_NV1 w__42) +++ (_get_HCR_EL2_Type_NV2
                            w__43))) == 0b111#3) : Bool)))))
          else (pure false) ) : SailM Bool )
        if (w__45 : Bool)
        then (pure true)
        else
          (do
            let w__49 ← (( do
              if ((← do
                   (HaveNVExt ())) : Bool)
              then
                (do
                  let w__47 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  let w__48 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure (((((_get_HCR_EL2_Type_NV w__47) +++ (_get_HCR_EL2_Type_NV1 w__48)) == 0b10#2) : Bool))))
              else (pure false) ) : SailM Bool )
            (pure w__49)))
  else (pure false)

/-- The ALLINT condition (`HaveFeatNMI` and the target level uses AArch64). -/
@[expose] noncomputable def nmiCond (target_el : BitVec 2) : SailM Bool := do
  let w__71 ← (( do
    if ((← do
         (HaveFeatNMI ())) : Bool)
    then
      (do
        let w__70 ← (( do (ELUsingAArch32 target_el) ) : SailM Bool )
        (pure (((! w__70) : Bool))))
    else (pure false) ) : SailM Bool )
  (pure w__71)

/-- The PAN-set condition, read once PSTATE.EL is the target level. -/
@[expose] noncomputable def panCond : SailM Bool := do
  let w__89 ← (( do
    if ((← do
         if ((← do
              (HavePANExt ())) : Bool)
         then
           (do
             if ((← do
                  let w__82 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                  (pure (((w__82.EL == EL1) : Bool)))) : Bool)
             then (pure true)
             else
               (do
                 if ((← do
                      let w__83 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                      (pure (((w__83.EL == EL2) : Bool)))) : Bool)
                 then
                   (do
                     (ELIsInHost EL0))
                 else (pure false)))
         else (pure false)) : Bool)
    then
      (do
        let w__88 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
        (pure ((((_get_SCTLRType_SPAN w__88) == 0#1) : Bool))))
    else (pure false) ) : SailM Bool )
  (pure w__89)

/-- The pre-state as the post-branch PSTATE reads see it: PSTATE.EL, nRW, SP already set for the target level. -/
@[expose] def entryView (el : BitVec 2) (s : State) : State :=
  { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 } } }


/-- The query results are the model's (`QueryD` for the queries that draw an UNKNOWN they then discard). Every
`EntryQ` field the receipt uses is tied here; `nmi` and `panSet` are read at `entryView`, the state the model reads
them in (PSTATE.EL / nRW / SP already the target's). L1 statement correction (2026-12-04, boss): `nvAdj`, `lower32`,
`exlocken`, `nmi`, `panSet` were previously unconstrained. Second correction (2026-12-04, boss; found by hw-1): `pc` is
read at `entryView`, where `BranchTo` evaluates `AArch64_BranchAddr` (after the PSTATE.EL update; under VHE the
pre-state's `IsInHost` differs). The vector address itself uses the pre-state PSTATE, as the vector-offset step does. Third correction (2026-12-04,
boss): the exception-class query is required only when the exception is reported (`reports rec`); for IRQ / FIQ the
model's `AArch64_ExceptionClass` is `Unreachable`, and entry never evaluates it. -/
@[expose] def EntryQ.Reads (q : EntryQ) (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (s : State) : Prop :=
  Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s q.psr ∧
  Query (HaveBTIExt ()) s q.bti ∧ Query (HavePANExt ()) s q.pan ∧ Query (HaveUAOExt ()) s q.uao ∧
  Query (HaveSSBSExt ()) s q.ssbs ∧ Query (HaveMTEExt ()) s q.mte ∧ Query (HaveGCS ()) s q.gcs ∧
  QueryD (SCTLR_read el) s q.sctlr ∧ QueryD (VBAR_read el) s q.vbar ∧
  Query (HaveNV2Ext ()) s q.nv2 ∧
  (reports rec = true → QueryD (AArch64_ExceptionClass (entryExc el rec q.nv2).exceptype el) s (q.ec, q.il)) ∧
  QueryD (AArch64_BranchAddr (vectorAddr q el s.regs.PSTATE off) el) (entryView el s) q.pc ∧
  QueryD (nvAdjCond el) s q.nvAdj ∧
  (s.regs.PSTATE.EL.toNat < el.toNat → QueryD (lowerUsing32 el) s q.lower32) ∧
  (q.gcs = true → s.regs.PSTATE.EL = el → QueryD (GetCurrentEXLOCKEN ()) s q.exlocken) ∧
  QueryD (nmiCond el) (entryView el s) q.nmi ∧
  QueryD panCond (entryView el s) q.panSet

/-- **E1 (statement).** The exception-entry receipt. -/
def TakeExceptionReceipt (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s →
    ∃ (q : EntryQ) (d : EntryDraws) (t : State),
      q.Reads el rec off s ∧
      AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧
      t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
      t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
        N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
      t.regs._PC = q.pc ∧
      (reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec) ∧
      (reports rec = true → t.regs.bank_BitVec_64 (farOf el) =
        if reportsFar rec.exceptype then rec.vaddress else d.farUnknown) ∧
      (reports rec = false → t.regs.bank_BitVec_64 (esrOf el) = s.regs.bank_BitVec_64 (esrOf el) ∧
        t.regs.bank_BitVec_64 (farOf el) = s.regs.bank_BitVec_64 (farOf el)) ∧
      (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs ∧
      t.mem = s.mem ∧ t.tags = s.tags

/-- **E1-obs (statement, v2 shape).** The receipt of an OBSERVED entry: whenever a run of `AArch64_TakeException`
from a state in the ordinary-entry context ends in an architectural exception, that exception is
`Error_ExceptionTaken` and the final state is the receipt. Model-internal errors (assertions) are not outcomes
(the schema's `NoModelError` is a separate obligation); the run never completes normally (`EndOfInstruction`). -/
@[expose] def TakeExceptionObserved (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s →
    (∀ v t, AArch64_TakeException el rec ret off s ≠ .ok v t) ∧
    ∀ (e : exception) (t : State), AArch64_TakeException el rec ret off s = .error (.User e) t →
    e = .Error_ExceptionTaken () ∧
    ∃ (q : EntryQ) (d : EntryDraws),
      q.Reads el rec off s ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧
      t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
      t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
        N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
      t.regs._PC = q.pc ∧
      (reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec) ∧
      (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs ∧
      t.mem = s.mem ∧ t.tags = s.tags

/-- **T1 (statement).** The BTYPE draw is oblivious when PSTATE.BTYPE is already zero. -/
def ZeroBtypeOblivious : Prop :=
  ∀ (q : EntryQ) (rec : ExceptionRecord) (d d' : EntryDraws), q.psr.extractLsb' 10 2 = 0#2 →
    d.farUnknown = d'.farUnknown → d.hpfarUnknown = d'.hpfarUnknown → entrySpsr q rec d = entrySpsr q rec d'

/-- **E1b (statement).** The saved SPSR carries the pre-entry NZCV in bits 31:28 (what the user projection reads
at the entered state), whatever the BTYPE draw and NV adjustment. -/
def EntrySpsrNzcv : Prop :=
  ∀ (s : State) (psr : BitVec 64) (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws),
    s.regs.PSTATE.nRW = 0#1 → Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr → q.psr = psr →
    (entrySpsr q rec d).extractLsb' 31 1 = s.regs.PSTATE.N ∧ (entrySpsr q rec d).extractLsb' 30 1 = s.regs.PSTATE.Z ∧
    (entrySpsr q rec d).extractLsb' 29 1 = s.regs.PSTATE.C ∧ (entrySpsr q rec d).extractLsb' 28 1 = s.regs.PSTATE.V

end IsaWitness.Std.Exception
