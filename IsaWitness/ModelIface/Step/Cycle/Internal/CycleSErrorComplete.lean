/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchBacking
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSErrorAbort
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSErrorHandler
public import IsaWitness.ModelIface.Step.Entry.Internal.InterruptSError

import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure.UserOnly

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- Family-agnostic instruction-fetch backing: every successful ordinary IFETCH
alternative targets Normal, non-MMIO, read-backed physical bytes after its leaf update. -/
def FetchRamBacked (s : State) (c : Cfg) : Prop :=
  ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      attrs.device = false ∧
      (∀ i, i < 4 → isMMIO (pa + i) = false) ∧
      ReadBacked 4 pa {s with mem := applyUpdate c.ee s.mem alt.update}

/-- Under family-agnostic IFETCH RAM backing, the absence of an instruction word
implies every translation alternative is a translation fault. -/
theorem fetchNone_fault_of_ramBacked {s : State} {c : Cfg}
    (scope : FetchScope s) (config : cfgAt s s.regs._PC = some c)
    (backed : FetchRamBacked s c) (absent : fetchWord? s s.regs._PC = none) :
    ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  intro alt member
  cases result : alt.outcome with
  | fault kind level => exact ⟨kind, level, rfl⟩
  | ok pa attrs nG gp =>
    obtain ⟨normal, nonMmio, physical⟩ := backed alt member pa attrs nG gp result
    have selected := fetchOk_unique_of_normal c (memOf s) s.regs._PC member result normal
    obtain ⟨word, found⟩ := fetchWord_of_readBacked s s.regs._PC c pa alt.update
      config scope.ready.aligned selected nonMmio physical
    rw [absent] at found
    cases found

/-- Under family-agnostic IFETCH RAM backing, a missing instruction word takes the
model's translation-fault handoff to routed exception entry. -/
theorem fetchAbortHandoff_of_ramBacked (s : State) (c : Cfg)
    (scope : FetchScope s) (config : cfgAt s s.regs._PC = some c)
    (backed : FetchRamBacked s c) (absent : fetchWord? s s.regs._PC = none)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false) :
    ∃ (ad : AddressDescriptor) (beforeAbort beforeEntry : State) (record : ExceptionRecord)
      (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧
      ad.fault.access.acctype = .AccessType_IFETCH ∧
      Exception.Drive.Same beforeAbort beforeEntry ∧ beforeAbort.regs._PC = s.regs._PC ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        ((take_exception (some ad.fault) >>= fun _ =>
          AArch64_TakeException (Exception.abortTarget
            (Regime.el2Enabled beforeAbort).1
            ((Register.HCR_EL2.get beforeAbort.regs).getLsbD 27)
                false) record s.regs._PC 0) >>= tail)
          beforeEntry :=
  fetch_abort_handoff s scope c config
    (fetchNone_fault_of_ramBacked scope config backed absent) context nv2Off

/-- A family-agnostic RAM-backed instruction fetch cannot throw SError at EL0. -/
theorem fetch_noSError_of_ramBacked (s : State) (c : Cfg)
    (scope : FetchScope s) (config : cfgAt s s.regs._PC = some c)
    (backed : FetchRamBacked s c)
    (context : Debug.UserCtx s)
    (nv2Off : featureAt s.regs .FEAT_NV2 = false) (nonReset : BttNotReset s.regs) :
    AvoidsSErrorAt (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s := by
  cases fetched : fetchWord? s s.regs._PC with
  | some word =>
    obtain ⟨_, _, _, _, result, _, _, _, _⟩ := fetchProducer s scope word fetched
    exact avoidsSErrorOfOk result
  | none =>
    have fault := fetchNone_fault_of_ramBacked scope config backed fetched
    obtain ⟨ad, beforeAbort, beforeEntry, record, tail, _, _, _, _, a64, branch, handoff⟩ :=
      fetch_abort_handoff_framed s scope c config fault context nv2Off
    have btt : BttNotReset beforeEntry.regs := by
      unfold BttNotReset at nonReset ⊢
      rw [branch]
      exact nonReset
    intro b t error
    rw [handoff] at error
    exact abortEntryTail_noSError _ _ record s.regs._PC 0 tail beforeEntry btt a64 b t error

/-- Family-agnostic `NoSErrorStep` over named feature hypotheses (`FEAT_NV2 = false`,
`FEAT_TME = false`), RAM-backed fetch, and a latched A64 decoder SError proof. -/
theorem cycle_noSError_of_latched_decoder {real : Type} [SailReal real] {P I : State → Prop}
    (ready : CycleInv P I CycleEpilogueReady)
    (decode : ∀ t, I t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧ FetchRamBacked s c)
    (nv2Off : ∀ s, P s → featureAt s.regs .FEAT_NV2 = false)
    (tmeOff : ∀ s, P s → featureAt s.regs .FEAT_TME = false) :
    NoSErrorStep (real := real) P := by
  obtain ⟨_, user, _, branch, entry, _⟩ := (cycleInv_iff P I CycleEpilogueReady).1 ready
  refine cycleTry_noSError_of_latched_decode ready ?_ ?_ decode
  · intro req t state
    exact a64PendingInterrupts_noSError req t (user t (entry t state))
      (branch t (entry t state)) (tmeOff t state)
  · intro s state scope _
    obtain ⟨c, config, backed⟩ := fetchMem s state
    have step := entry s state
    exact fetch_noSError_of_ramBacked s c scope config backed (user s step)
      (nv2Off s state) (branch s step)

/-- Family-agnostic `NoSErrorStep` for an unlatched A64 decoder SError proof. -/
theorem cycle_noSError_of_decoder {real : Type} [SailReal real] {P I : State → Prop}
    (ready : CycleInv P I CycleEpilogueReady)
    (decode : ∀ word t, I t → AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) t)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧ FetchRamBacked s c)
    (nv2Off : ∀ s, P s → featureAt s.regs .FEAT_NV2 = false)
    (tmeOff : ∀ s, P s → featureAt s.regs .FEAT_TME = false) :
    NoSErrorStep (real := real) P :=
  cycle_noSError_of_latched_decoder ready (fun t phase _ => decode _ t phase)
    fetchMem nv2Off tmeOff


end IsaWitness.Std.UserView
end
