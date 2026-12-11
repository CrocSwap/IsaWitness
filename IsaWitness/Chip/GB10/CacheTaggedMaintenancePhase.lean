/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheTagZeroPhase
public import IsaWitness.Chip.GB10.CacheZeroMaintenancePhase
import all IsaWitness.Chip.GB10.CacheTagZeroPhase
import all IsaWitness.Chip.GB10.CacheZeroMaintenancePhase
import all IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1750000
set_option Elab.async false

/-- MemZero only reaches tag storage if its ordinary translation descriptor is allocation-tagged. -/
def TagZeroTranslation (base : State) : Prop :=
  ∀ va size acc, acc.acctype = .AccessType_DCZero → acc.el = EL0 → acc.ss = .SS_NonSecure →
    acc.ls64 = false → acc.tagaccess = true → acc.tagchecked = false →
    CachePost base (AArch64_TranslateAddress va acc (IsAligned__1 va TAG_GRANULE) size) TagZeroReturn

private theorem zeroTaggedSource (base : State) (value : BitVec 64) (data : Bool)
    (phase : CycleExecReady base)
    (rest : ∀ n : Nat, OutcomeFrom base (do
      let acc ← CreateAccDescDCZero true false
      AArch64_TagMemZero value (Align_bits value n) acc n
      if data then AArch64_DataMemZero value (Align_bits value n) acc n else pure ())) :
    OutcomeFrom base (AArch64_MemZero value (if data then .CacheType_Data_Tag else .CacheType_Tag)) := by
  unfold AArch64_MemZero
  cases data <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      show (CacheType.CacheType_Tag == .CacheType_Data_Tag) = false from rfl,
      show (CacheType.CacheType_Data_Tag == .CacheType_Tag) = false from rfl,
      show (CacheType.CacheType_Data_Tag == .CacheType_Data) = false from rfl,
      show (CacheType.CacheType_Tag == .CacheType_Data) = false from rfl,
      show (CacheType.CacheType_Tag == .CacheType_Tag) = true from rfl,
      show (CacheType.CacheType_Data_Tag == .CacheType_Data_Tag) = true from rfl,
      Bool.true_or, Bool.false_or] at rest ⊢
  all_goals
    repeat' first
      | ev_beta
      | ev_jp
      | ev_hyp
      | with_reducible exact rest _
      | (ev_head Bind.bind; first
          | refine terminalBind base _ _ ?_ (fun _ => ?_)
          | refine framedBind base _ _ ?_ (fun _ => ?_))
      | (ev_head ite; first | apply terminalIte | apply framedIte)
      | (ev_head Pure.pure; first
          | exact framedPure _ _ phase
          | exact fun t same => (framedPure _ _ phase t same).1)
      | (ev_head ArmFull.readReg; exact framedRead _ _ phase)
      | (ev_head ArmFull.assert; exact framedAssert _ _ _ phase)
      | (ev_head HaveMTE2Ext; exact framedFeature _ .FEAT_MTE2 phase)

theorem memZeroTagged (base : State) (value : BitVec 64) (data : Bool)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base)
    (faults : ReturnedCacheFaults base) (tags : TagZeroTranslation base) :
    ∀ s, s.regs = base.regs →
      DecoderOutcome (AArch64_MemZero value (if data then .CacheType_Data_Tag else .CacheType_Tag)) s := by
  apply zeroTaggedSource base value data phase
  intro n s same
  obtain ⟨acc, t, created, regs, access, el, security, ls64, tagaccess, tagchecked⟩ :=
    zeroDescriptor_run true false s (Decode.cycleExecReady_sameRegs same phase) (vheShapeOfRegs same shape)
  refine decoderOutcome_of_eq (bind_okS created) ?_
  let va := Align_bits value n
  have frame : walkSnapshot t = walkSnapshot base :=
    congrArg (Footprint.restore walkWrites default) (regs.trans same)
  have tag := tagZeroOutcome base value va acc n phase latch shape.hardware.full access ls64 tagaccess tagchecked
    (tags va n acc access el security ls64 tagaccess tagchecked) t frame
  refine decoderOutcome_bind _ _ t tag.1 (fun _ u ran live => ?_)
  have sameU := (tag.2 _ u ran).trans frame
  cases data
  · exact cycleDecodeOutcome_of_ok rfl live
  · apply dataZeroOfTranslation value va acc n u live (cacheWalk_matches gb10 sameU shape.hardware.full)
    intro q sameQ
    have frameQ := (congrArg (Footprint.restore walkWrites default) sameQ).trans sameU
    obtain ⟨outcome, post⟩ := translateCache base phase faults va acc true n (.inr (.inr access)) el security ls64 q frameQ
    refine ⟨outcome, ?_⟩
    intro ad finish result
    obtain ⟨frameFinish, safe⟩ := post ad finish result
    have allSame := frameFinish.trans frameQ
    exact ⟨cacheWalk_latch allSame latch, cacheWalk_matches gb10 allSame shape.hardware.full, safe⟩

end IsaWitness.Chip.GB10.CacheMaintenance
end
