/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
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

private noncomputable def zeroDescriptor (s : State) (tagaccess tagchecked : Bool) : AccessDescriptor :=
  { newAccDescGPR0 (adDraw s) s.regs with
    acctype := .AccessType_DCZero
    write := true
    pan := true
    tagaccess := tagaccess
    tagchecked := tagchecked }

private theorem zeroDescriptor_full_run (tagaccess tagchecked : Bool) (s : State) (phase : CycleExecReady s) (shape : VheWitnessShape s) :
    Runs (CreateAccDescDCZero tagaccess tagchecked) s (fun acc t => Frame s t ∧
      acc.acctype = .AccessType_DCZero ∧ acc.el = EL0 ∧
      acc.ss = .SS_NonSecure ∧ acc.ls64 = false ∧
      acc.tagaccess = tagaccess ∧ acc.tagchecked = tagchecked ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false) := by
  obtain ⟨step, secure⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨noRme, el3, ns⟩ := secure
  have user := step.user
  let t1 := bumpState 769 s
  let t2 := skipState (security0Sites s.regs) t1
  let t3 := skipState (mpamGPR0Sites s.regs) t2
  have frame2 : t2.regs = s.regs := (skipState_regs _ _).trans (bump_regs _ _)
  have frame3 : t3.regs = s.regs := (skipState_regs _ _).trans frame2
  have sameMPAM : GenMPAMcurEL .AccessType_DCZero t2 = GenMPAMcurEL .AccessType_GPR t2 := rfl
  let seed := {newAccDescGPR0 (adDraw s) s.regs with acctype := AccessType.AccessType_DCZero}
  have init : NewAccDesc .AccessType_DCZero s = .ok seed t3 := by
    unfold NewAccDesc
    simp only [bind_assoc]
    refine (bind_okS (occLabel_run 769 s)).trans ?_
    refine (bind_okS (adDraw_eq s)).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (securityStateAtEL_run' _ user.el0 t1 user.noAArch32Above user.securityEncoding)).trans ?_
    refine (bind_okS (sameMPAM.trans (genMpamCur_run _ t2 frame2 user.el0 user.noAArch32Above
      user.aa64el0 user.securityEncoding user.aarch64))).trans ?_
    rfl
  have full : Frame s t3 := (Mem.Store.frame_bump 769 s).trans ((Mem.Store.frame_skip _ t1).trans (Mem.Store.frame_skip _ t2))
  refine ⟨zeroDescriptor s tagaccess tagchecked, t3, ?_, full, rfl, user.el0, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold CreateAccDescDCZero
    refine (bind_okS init).trans ?_
    have tmeOff : HaveTME () t3 = .ok false t3 := by
      rw [HaveTME, feature_run, frame3, gb10_no_tme shape.hardware.full]
    have transactional : (do
        if ← HaveTME () then
          let state ← readReg Register.TSTATE
          pure (state.depth >b 0)
        else pure false : SailM Bool) t3 = .ok false t3 := (bind_okS tmeOff).trans rfl
    exact (bind_okS transactional).trans rfl
  · change security0 s.regs = .SS_NonSecure
    simp [security0, noRme, el3]
    exact ns

private theorem zeroDescriptor_run (tagaccess tagchecked : Bool) (s : State)
    (phase : CycleExecReady s) (shape : VheWitnessShape s) :
    Runs (CreateAccDescDCZero tagaccess tagchecked) s (fun acc t => t.regs = s.regs ∧
      acc.acctype = .AccessType_DCZero ∧ acc.el = EL0 ∧
      acc.ss = .SS_NonSecure ∧ acc.ls64 = false ∧
      acc.tagaccess = tagaccess ∧ acc.tagchecked = tagchecked) := by
  refine (zeroDescriptor_full_run tagaccess tagchecked s phase shape).mono ?_
  rintro _ _ ⟨frame, kind, el, security, ls64, tag, checked, _⟩
  exact ⟨frame.1, kind, el, security, ls64, tag, checked⟩

/-- DC ZVA uses the same returned-fault proof as instruction and data cache maintenance. -/
theorem memZeroData (base : State) (value : BitVec 64) (phase : CycleExecReady base)
    (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base)
    (faults : ReturnedCacheFaults base) :
    ∀ t, t.regs = base.regs → DecoderOutcome (AArch64_MemZero value .CacheType_Data) t := by
  apply memZeroOfTranslation base value phase shape
  intro va size acc t same ⟨before, after, regs, actual⟩
  obtain ⟨d, q, ran, _, access, el, security, ls64, _, _⟩ :=
    zeroDescriptor_run false true before (Decode.cycleExecReady_sameRegs regs phase) (vheShapeOfRegs regs shape)
  rw [ran] at actual
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj actual
  have snapshot : walkSnapshot t = walkSnapshot base := congrArg (Footprint.restore walkWrites default) same
  obtain ⟨outcome, returned⟩ :=
    translateCache base phase faults va d true (size : Int) (.inr (.inr access)) el security ls64 t snapshot
  refine ⟨outcome, ?_⟩
  intro ad u ran
  obtain ⟨frame, safe⟩ := returned ad u ran
  have full := frame.trans snapshot
  exact ⟨cacheWalk_latch full latch, cacheWalk_matches gb10 full shape.hardware.full, safe⟩

end IsaWitness.Chip.GB10.CacheMaintenance
end
