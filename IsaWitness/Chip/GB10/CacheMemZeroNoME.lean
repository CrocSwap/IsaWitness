/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheBackedTranslate
public import IsaWitness.Chip.GB10.CacheZeroMaintenancePhase
public import IsaWitness.Chip.GB10.CacheTagZeroPhase
import all IsaWitness.Chip.GB10.CacheTagZeroPhase
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem noME_bindOfRun {α β : Type} {q : SailM α} {k : α → SailM β}
    {s t : State} {a : α} (actual : q s = .ok a t) (tail : NoME (k a) t) :
    NoME (q >>= k) s := by
  refine noME_bind (noME_of_ok actual) fun b u got => ?_
  rw [actual] at got
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj got
  exact tail

/-- The data-zero body needs a total translation at the actual state after its
setup. A returned fault takes the data-abort path. Otherwise each byte write
finishes normally, including the model's UART case. -/
theorem dataMemZero_noME_of_translation (value va : BitVec 64) (acc : AccessDescriptor) (size : Nat)
    (s : State) (matched : MatchesChipFull gb10 s.regs)
    (translate : ∀ t, t.regs = s.regs → t.mem = s.mem →
      NoME (AArch64_TranslateAddress va acc true size) t ∧
      ∀ ad u, AArch64_TranslateAddress va acc true size t = .ok ad u →
        CycleExecReady u ∧ ThisInstrA64 u.regs ∧ MatchesChipFull gb10 u.regs ∧ FaultSafe ad) :
    NoME (AArch64_DataMemZero value va acc size) s := by
  let draw : SailM PhysMemRetStatus := do undefined_PhysMemRetStatus (← occLabel 1677) ()
  have drawn : FrameOk draw := FrameOk.bind (FrameOk.occ 1677) IsaWitness.Std.Mem.Store.FrameOk.undefPMRS
  obtain ⟨status, t, drawRun, frame⟩ := drawn s
  have tagOff (u : State) (same : u.regs = s.regs) (tag : Bool) :
      (do let mte ← HaveMTE2Ext (); pure (mte && tag) : SailM Bool) u = .ok false u := by
    have mte : HaveMTE2Ext () u = .ok false u := by
      rw [HaveMTE2Ext, feature_run, same, gb10_no_mte2 matched]
    exact (bind_okS mte).trans rfl
  unfold AArch64_DataMemZero
  refine noME_bindOfRun drawRun ?_
  refine noME_bindOfRun (tagOff t frame.1 acc.tagaccess) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine noME_bindOfRun (tagOff t frame.1 acc.tagchecked) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  obtain ⟨trans, finish⟩ := translate t frame.1 frame.2.1
  refine noME_bind trans fun ad u actual => ?_
  obtain ⟨live, enc, profile, safe⟩ := finish ad u actual
  by_cases fault : IsFault ad = true
  · obtain ⟨fields, kind⟩ := safe fault
    have debug : IsDebugException ad.fault = pure (ad.fault.statuscode == Fault.Fault_Debug) := by
      unfold IsDebugException
      simp only [show (bne ad.fault.statuscode Fault.Fault_None) = true from fault]
      rfl
    have raises (address : BitVec 64) := gb10_dataAbort_outcome address ad.fault u live fields kind enc profile
    simp only [fault, ↓reduceIte, debug, pure_bind]
    split
    · obtain ⟨endState, performed, _⟩ := raises va
      simp [NoME, Outcome.of, bind, EStateM.bind, performed]
    · obtain ⟨endState, performed, _⟩ := raises value
      simp [NoME, Outcome.of, bind, EStateM.bind, performed]
  · simp only [fault]
    have tme : HaveTME () u = .ok false u := by
      rw [HaveTME, feature_run, gb10_no_tme profile]
    refine noME_bindOfRun tme ?_
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    suffices total : Runs _ u (fun (_ : Unit) _ => True) by
      obtain ⟨_, _, actual, _⟩ := total
      exact noME_of_ok actual
    simp only [bind_assoc, pure_bind]
    apply Runs.bind
    refine (IsaWitness.Std.Mem.Store.runs_forIn_bounds size _ (fun _ _ q => q.regs = u.regs) ?_ _ _ rfl rfl).mono ?_
    · intro i _ pair q regs
      obtain ⟨desc, prior⟩ := pair
      obtain ⟨result, z, write, clean, sameZ⟩ := zeroByteRuns desc acc q
      have tags : HaveMTE2Ext () q = .ok false q := by
        rw [HaveMTE2Ext, feature_run, regs, gb10_no_mte2 profile]
      let next := {desc with paddress := {desc.paddress with address := BitVec.addInt desc.paddress.address 1}}
      refine ⟨.yield (next, result), z, ?_, ⟨_, rfl, sameZ.trans regs⟩⟩
      rw [bind_okS tags]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [show Zeros (n := 8) = 0#8 from rfl, bind_okS write]
      simp [clean, next, pure, EStateM.pure]
    · exact fun _ _ _ => Runs.pure True.intro

/-- The tag-zero body routes alignment and translation faults and skips the
tag-memory path when a successful translation returns an untagged leaf. -/
theorem tagMemZero_noME_of_translation (value va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (s : State) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (kind : acc.acctype = .AccessType_DCZero) (ls64 : acc.ls64 = false)
    (access : acc.tagaccess = true) (checked : acc.tagchecked = false)
    (translate : ∀ t, t.regs = s.regs → t.mem = s.mem →
      NoME (AArch64_TranslateAddress va acc (IsAligned__1 va TAG_GRANULE) size) t ∧
      ∀ ad u, AArch64_TranslateAddress va acc (IsAligned__1 va TAG_GRANULE) size t = .ok ad u →
        CycleExecReady u ∧ ThisInstrA64 u.regs ∧ MatchesChipFull gb10 u.regs ∧ TagZeroReturn ad) :
    NoME (AArch64_TagMemZero value va acc size) s := by
  let draw : SailM PhysMemRetStatus := do undefined_PhysMemRetStatus (← occLabel 1678) ()
  have drawn : FrameOk draw := FrameOk.bind (FrameOk.occ 1678) IsaWitness.Std.Mem.Store.FrameOk.undefPMRS
  obtain ⟨status, t, observed, frame⟩ := drawn s
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [kind]; rfl
  have live := Decode.cycleExecReady_sameRegs frame.1 phase
  unfold AArch64_TagMemZero
  refine noME_bindOfRun observed ?_
  simp only [access, checked, Bool.not_false, Bool.and_self, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  split
  · obtain ⟨fault, u, ran, regs, fields, accessEq⟩ := alignmentHandoff t acc ls64
    rw [bind_assoc]
    refine noME_bind (noME_of_ok ran) fun f n actual => ?_
    rw [ran] at actual
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj actual
    have atSite := regs.trans frame.1
    have liveU := Decode.cycleExecReady_sameRegs regs live
    have ⟨finish, took, _⟩ := gb10_dataAbort_outcome va fault u liveU fields
      (by rw [accessEq]; exact noFetch) (atSite.symm ▸ latch) (atSite.symm ▸ matched)
    simp [NoME, Outcome.of, bind, EStateM.bind, took]
  · have mte : HaveMTE2Ext () t = .ok false t := by
      rw [HaveMTE2Ext, feature_run, frame.1, gb10_no_mte2 matched]
    refine noME_bindOfRun mte ?_
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    obtain ⟨trans, finish⟩ := translate t frame.1 frame.2.1
    refine noME_bind trans fun ad u actual => ?_
    obtain ⟨liveU, enc, profile, returned⟩ := finish ad u actual
    cases fault : IsFault ad
    · simp only [Bool.false_eq_true, ↓reduceIte, access, Bool.not_true, Bool.false_or]
      have noTags := returned.2 fault
      have different : (bne ad.memattrs.tags MemTagType.MemTag_AllocationTagged) = true := by
        cases tags : ad.memattrs.tags <;> first | rfl | exact (noTags tags).elim
      simp only [different, ↓reduceIte]
      exact noME_of_ok rfl
    · obtain ⟨fields, kind⟩ := returned.1 fault
      have debug : IsDebugException ad.fault = pure (ad.fault.statuscode == Fault.Fault_Debug) := by
        unfold IsDebugException
        have n : (bne ad.fault.statuscode Fault.Fault_None) = true := fault
        simp only [n]
        rfl
      have raises (address : BitVec 64) := gb10_dataAbort_outcome address ad.fault u liveU fields kind enc profile
      simp only [↓reduceIte, debug, pure_bind]
      split
      · obtain ⟨finish, took, _⟩ := raises va
        simp [NoME, Outcome.of, bind, EStateM.bind, took]
      · obtain ⟨finish, took, _⟩ := raises value
        simp [NoME, Outcome.of, bind, EStateM.bind, took]

end IsaWitness.Chip.GB10.CacheMaintenance
end
