/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Mem IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem cacheAbort (base : State) (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs)
    (cfg : MatchesChipFull gb10 base.regs) (va : BitVec 64) (fault : FaultRecord)
    (safe : TranslationFaultShape fault) (noFetch : (fault.access.acctype == .AccessType_IFETCH) = false)
    (next : Unit → SailM Unit) :
    CacheAction base (AArch64_Abort va fault >>= next) := by
  intro s same
  obtain ⟨t, actual, epilogue⟩ := gb10_dataAbort_outcome va fault s (execReady_of_snapshot phase same)
    safe noFetch (cacheWalk_latch same latch) (cacheWalk_matches gb10 same cfg)
  have failed : (AArch64_Abort va fault >>= next) s = .error (.User (.Error_ExceptionTaken ())) t := by
    simp only [bind, EStateM.bind, actual]
  refine ⟨cycleDecodeOutcome_of_taken failed epilogue, ?_⟩
  intro v u h
  rw [failed] at h
  cases h

private theorem gpcNone (s : State) :
    ∃ g t, GPCNoFault () s = .ok g t ∧ t.regs = s.regs ∧ g.gpf = .GPCF_None := by
  let t := bumpState 883 s
  obtain ⟨seed, draw⟩ : ∃ g, undefined_GPCFRecord (nextLabel 883 s) () t = .ok g t := ⟨_, rfl⟩
  refine ⟨{ seed with gpf := .GPCF_None }, t, ?_, rfl, rfl⟩
  unfold GPCNoFault
  rw [bind_assoc, bind_okS (occLabel_run 883 s), bind_okS draw]
  rfl

private def alignmentResult (acc : AccessDescriptor) (seed : FaultRecord) (g : GPCFRecord) : FaultRecord :=
  { seed with
    statuscode := .Fault_Alignment
    level := 0
    access := acc
    secondstage := false
    s2fs1walk := false
    write := !acc.read && acc.write
    gpcfs2walk := false
    gpcf := g }

private theorem alignmentHandoff (s : State) (acc : AccessDescriptor)
    (ls64 : acc.ls64 = false) :
    ∃ fault t, AlignmentFault acc s = .ok fault t ∧ t.regs = s.regs ∧
      TranslationFaultShape fault ∧ fault.access = acc := by
  let r := bumpState 1251 s
  obtain ⟨seed, draw⟩ : ∃ seed, undefined_FaultRecord (nextLabel 1251 s) () r = .ok seed r := ⟨_, rfl⟩
  obtain ⟨g, t, gpc, frame, hg⟩ := gpcNone r
  refine ⟨alignmentResult acc seed g, t, ?_, frame, ⟨.inr (.inr (.inr (.inr rfl))), show (0 : Int) ≤ 0 from by decide, show (0 : Int) ≤ 3 from by decide, rfl, hg, ls64⟩, rfl⟩
  unfold AlignmentFault
  rw [bind_assoc, bind_okS (occLabel_run 1251 s), bind_okS draw, bind_okS gpc]
  rfl

private theorem alignmentAbort (base : State) (va : BitVec 64) (acc : AccessDescriptor)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (cfg : MatchesChipFull gb10 base.regs)
    (ls64 : acc.ls64 = false) (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (next : Unit → SailM Unit) :
    CacheAction base ((do let fault ← AlignmentFault acc; AArch64_Abort va fault) >>= next) := by
  rw [bind_assoc]
  intro s same
  obtain ⟨fault, t, ran, regs, safe, fetch⟩ := alignmentHandoff s acc ls64
  have frame := (congrArg (Footprint.restore walkWrites default) regs).trans same
  have noInstruction : (fault.access.acctype == .AccessType_IFETCH) = false := by rw [fetch]; exact noFetch
  have tail := cacheAbort base phase latch cfg va fault safe noInstruction next t frame
  refine ⟨decoderOutcome_of_eq (bind_okS ran) tail.1, ?_⟩
  intro v u result
  exact (tail.2 _ _ ((bind_okS ran).symm.trans result)).trans frame |>.trans same.symm

def TagZeroReturn (ad : AddressDescriptor) : Prop :=
  FaultSafe ad ∧ (IsFault ad = false → ad.memattrs.tags ≠ .MemTag_AllocationTagged)

theorem tagZeroOutcome (base : State) (value va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (phase : CycleExecReady base) (enc : ThisInstrA64 base.regs) (cfg : MatchesChipFull gb10 base.regs)
    (acctype : acc.acctype = .AccessType_DCZero) (ls64 : acc.ls64 = false)
    (access : acc.tagaccess = true) (checked : acc.tagchecked = false)
    (translate : CachePost base (AArch64_TranslateAddress va acc (IsAligned__1 va TAG_GRANULE) size) TagZeroReturn) :
    CacheAction base (AArch64_TagMemZero value va acc size) := by
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [acctype]; rfl
  have draw : CacheAction base (do undefined_PhysMemRetStatus (← occLabel 1678) ()) := by
    intro s same
    have framed : FrameOk (do undefined_PhysMemRetStatus (← occLabel 1678) ()) :=
      FrameOk.bind (FrameOk.occ 1678) IsaWitness.Std.Mem.Store.FrameOk.undefPMRS
    obtain ⟨status, t, ran, frame⟩ := framed s
    refine ⟨cycleDecodeOutcome_of_ok ran (Decode.cycleExecReady_sameRegs frame.1 (execReady_of_snapshot phase same)), ?_⟩
    intro w u eq
    rw [ran] at eq
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj eq
    exact congrArg (Footprint.restore walkWrites default) frame.1
  have mte : CachePost base (HaveMTE2Ext ()) (· = false) := by
    intro s same
    have ran : HaveMTE2Ext () s = .ok false s := by
      rw [HaveMTE2Ext, feature_run, gb10_no_mte2 (cacheWalk_matches gb10 same cfg)]
    refine ⟨cycleDecodeOutcome_of_ok ran (execReady_of_snapshot phase same), ?_⟩
    intro b t eq
    rw [ran] at eq
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj eq
    exact ⟨rfl, rfl⟩
  have done : CacheAction base (pure () : SailM Unit) :=
    cacheSame base _ phase (fun s h => SystemPhase.framedPure s _ h)
  unfold AArch64_TagMemZero
  refine cacheBind base _ _ draw (fun _ => ?_)
  simp only [access, checked, Bool.not_false, Bool.and_self, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  split
  · exact alignmentAbort base va acc phase enc cfg ls64 noFetch _
  rename_i aligned
  refine cachePostBind base (HaveMTE2Ext ()) _ (· = false) mte (fun b hb => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine cachePostBind base _ _ TagZeroReturn translate (fun ad ret => ?_)
  cases hf : IsFault ad
  · simp only [Bool.false_eq_true, ↓reduceIte, access, Bool.not_true, Bool.false_or]
    have tags := ret.2 hf
    have different : (bne ad.memattrs.tags MemTagType.MemTag_AllocationTagged) = true := by
      cases h : ad.memattrs.tags <;> first | rfl | exact (tags h).elim
    simpa only [different, ↓reduceIte] using done
  · have safe := ret.1 hf
    have debug : IsDebugException ad.fault = pure (ad.fault.statuscode == Fault.Fault_Debug) := by
      unfold IsDebugException
      have n : (bne ad.fault.statuscode Fault.Fault_None) = true := hf
      simp only [n]
      rfl
    simp only [↓reduceIte, debug, pure_bind]
    split <;> rename_i route
    all_goals exact cacheAbort base phase enc cfg _ ad.fault safe.1 safe.2 _


end IsaWitness.Chip.GB10.CacheMaintenance
end
