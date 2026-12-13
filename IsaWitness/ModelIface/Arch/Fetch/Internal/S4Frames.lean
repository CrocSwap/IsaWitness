/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs

@[expose] public noncomputable section
/-!
# IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames

NEW (SPRINT-90, CHEAP-60, D796/D782, cycle-design; private to ModelIface.Arch): what the v10 S4
proof `Cycle/Proof/S4Fetch` cites that rewrite does not have: three v10 definitions (verbatim,
made non-private) and a Facts class stating eleven v10 lemmas verbatim (from `UserView.Fetch`,
`UserView.Entry`, `UserView.Decode.Handoff`, `UserView.Cycle`, `Cycle/Proof/Fetch*`). The closed
instance comes when those UserView modules land (l6-2).
-/
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView
set_option autoImplicit false

def cutRegs (s : State) : Regs :=
  Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)

def fetchAbortRegs (s : IsaWitness.Std.State) (guarded : Option Bool) : Regs :=
  match guarded with
  | none => cutRegs s
  | some gp => Register.InGuardedPage.set gp (cutRegs s)

def fetchAbortRoute (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit) (vaddress
    : (BitVec 64)) (fault : FaultRecord) : SailM Unit := do
  let w__0 ← (( do (IsDebugException fault) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((BEq.beq fault.access.acctype AccessType.AccessType_IFETCH) : Bool)
      then
        (do
          let w__2 ← (( do
            (pure ((← do
                  (UsingAArch32 ())) && ((fault.debugmoe == DebugException_VectorCatch) : Bool))) )
            : SailM Bool )
          if (w__2 : Bool)
          then
            (do
              (AArch64_VectorCatchException fault))
          else
            (do
              (AArch64_BreakpointException fault)))
      else
        (do
          (AArch64_WatchpointException vaddress fault)))
  else
    (do
      let w__4 ← (( do
        if (((bne fault.gpcf.gpf GPCF.GPCF_None) : Bool) : Bool)
        then
          (do
            (ReportAsGPCException fault))
        else (pure false) ) : SailM Bool )
      if (w__4 : Bool)
      then
        (do
          (TakeGPCException vaddress fault))
      else
        (do
          if ((BEq.beq fault.access.acctype AccessType.AccessType_IFETCH) : Bool)
          then
            (do
              (instructionAbortRoute onEntry vaddress fault))
          else
            (do
              (AArch64_DataAbort vaddress fault))))

omit hMF in
/-- Facts restated from v10 (verbatim statements). -/
class _root_.IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  takeException_el0_taken_fetchKind : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (el0 : s.regs.PSTATE.EL = EL0) (cfg : EntryLivenessConfig s.regs)
    (recKind : rec.exceptype = .Exception_PCAlignment ∨ rec.exceptype = .Exception_IllegalState)
        (recNoPa : rec.pavalid = false),
    ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t
  exceptionEntry_ctx_of_halted : ∀ (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (targetLevels : target = EL1 ∨ target = EL2)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true),
    Iesb.EntryCtx target before
  actualFetchAbortCut : ∀ (s : IsaWitness.Std.State) (scope : FetchScopeNS s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false),
    ∃ (ad : AddressDescriptor) (beforeAbort : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Debug.UserCtx beforeAbort ∧ ∃ gp,
        beforeAbort.regs = fetchAbortRegs s gp ∧
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
          (AArch64_Abort s.regs._PC ad.fault >>= tail) beforeAbort
  checkIllegalState_route : ∀ (t : State) (el0 : t.regs.PSTATE.EL = 0#2)
    (il : t.regs.PSTATE.IL = 1#1) (h3 : featureAt t.regs .FEAT_AA32EL3 = false),
    ∃ (target : BitVec 2) (entry : State) (exc : ExceptionRecord),
      (target = EL1 ∨ target = EL2) ∧ (target = EL2 → (Regime.el2Enabled entry).1 = true) ∧
      entry.regs = t.regs ∧ exc.exceptype = .Exception_IllegalState ∧ exc.pavalid = false ∧
      AArch64_CheckIllegalState () t = AArch64_TakeException target exc t.regs._PC 0 entry
  fetchInstr_illegal_cut : ∀ (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (hn : s.regs.PSTATE.nRW = 0#1)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (c : Cfg) (descriptor : ifetchAcc s = some acc)
    (scope : InScope s s.regs._PC acc c)
    (word : BitVec 32) (view : fetchWord? s s.regs._PC = some word),
    ∃ (t : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      t.regs = fetchRegs s s.regs._PC ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_CheckIllegalState () >>= k) t
  fetchInstr_pcAlignment_cut : ∀ (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hmis : s.regs._PC.toNat % 4 ≠ 0),
    ∃ (u : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      Frame { s with regs := (Register.__InstructionStep.set false (Register.BTypeCompatible.set
                       false s.regs)) } u ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_PCAlignmentFault () >>= k) u
  userCtx_cutRegs : ∀ {s t : State} (context : Debug.UserCtx s) (regs : t.regs = cutRegs s),
    Debug.UserCtx t
  fetchAbortRoute_agrees : fetchAbortRoute AArch64_TakeException = AArch64_Abort
  fetchProducer : FetchProducerNS
  fetch_word_and_guarded : ∀ (equiv : TranslateEquiv) {s : State} (scope : FetchScopeNS s)
    {word : BitVec 32} (view : fetchWord? s s.regs._PC = some word),
    ∃ t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t ∧
      el0FetchGuarded? s s.regs._PC = some (Register.InGuardedPage.get t.regs)
  haltedAt_of_off : ∀ {s : State} (h : Debug.Off s),
    haltedAt s.regs = false

omit hMF in
/-- D847 OPEN: the S4Frames.Facts fields with no proof in rewrite yet (9 of 11);
the rest are proved in `Arch.Fetch.Internal.S4Proofs` and `S4Frames.Facts` follows
(Arch.Export.S4). -/
class _root_.IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Open [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  takeException_el0_taken_fetchKind : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (el0 : s.regs.PSTATE.EL = EL0) (cfg : EntryLivenessConfig s.regs)
    (recKind : rec.exceptype = .Exception_PCAlignment ∨ rec.exceptype = .Exception_IllegalState)
        (recNoPa : rec.pavalid = false),
    ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t
  exceptionEntry_ctx_of_halted : ∀ (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (targetLevels : target = EL1 ∨ target = EL2)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true),
    Iesb.EntryCtx target before
  actualFetchAbortCut : ∀ (s : IsaWitness.Std.State) (scope : FetchScopeNS s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false),
    ∃ (ad : AddressDescriptor) (beforeAbort : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Debug.UserCtx beforeAbort ∧ ∃ gp,
        beforeAbort.regs = fetchAbortRegs s gp ∧
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
          (AArch64_Abort s.regs._PC ad.fault >>= tail) beforeAbort
  checkIllegalState_route : ∀ (t : State) (el0 : t.regs.PSTATE.EL = 0#2)
    (il : t.regs.PSTATE.IL = 1#1) (h3 : featureAt t.regs .FEAT_AA32EL3 = false),
    ∃ (target : BitVec 2) (entry : State) (exc : ExceptionRecord),
      (target = EL1 ∨ target = EL2) ∧ (target = EL2 → (Regime.el2Enabled entry).1 = true) ∧
      entry.regs = t.regs ∧ exc.exceptype = .Exception_IllegalState ∧ exc.pavalid = false ∧
      AArch64_CheckIllegalState () t = AArch64_TakeException target exc t.regs._PC 0 entry
  fetchInstr_illegal_cut : ∀ (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (hn : s.regs.PSTATE.nRW = 0#1)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (c : Cfg) (descriptor : ifetchAcc s = some acc)
    (scope : InScope s s.regs._PC acc c)
    (word : BitVec 32) (view : fetchWord? s s.regs._PC = some word),
    ∃ (t : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      t.regs = fetchRegs s s.regs._PC ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_CheckIllegalState () >>= k) t
  fetchInstr_pcAlignment_cut : ∀ (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hmis : s.regs._PC.toNat % 4 ≠ 0),
    ∃ (u : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      Frame { s with regs := (Register.__InstructionStep.set false (Register.BTypeCompatible.set
                       false s.regs)) } u ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_PCAlignmentFault () >>= k) u
  userCtx_cutRegs : ∀ {s t : State} (context : Debug.UserCtx s) (regs : t.regs = cutRegs s),
    Debug.UserCtx t
  fetchProducer : FetchProducerNS
  fetch_word_and_guarded : ∀ (equiv : TranslateEquiv) {s : State} (scope : FetchScopeNS s)
    {word : BitVec 32} (view : fetchWord? s s.regs._PC = some word),
    ∃ t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t ∧
      el0FetchGuarded? s s.regs._PC = some (Register.InGuardedPage.get t.regs)

end IsaWitness.Std.UserView
