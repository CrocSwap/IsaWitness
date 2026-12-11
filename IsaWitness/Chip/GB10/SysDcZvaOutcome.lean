
/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Chip.GB10.SystemTrapPhaseFrame
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Forms.System IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

private def OutcomeFrom {α : Type} (base : State) (action : SailM α) : Prop :=
  ∀ s, s.regs = base.regs → DecoderOutcome action s

private theorem terminalBind {α β : Type} (base : State) (a : SailM α) (next : α → SailM β)
    (first : FramedAction base a) (rest : ∀ v, OutcomeFrom base (next v)) :
    OutcomeFrom base (EStateM.bind a next) := by
  intro s same
  obtain ⟨outcome, framed⟩ := first s same
  exact decoderOutcome_bind a next s outcome
    (fun v t actual _ => rest v t ((framed v t actual).trans same))

private theorem terminalIte {α : Type} {base : State} {p : Prop} [Decidable p] {a b : SailM α}
    (yes : OutcomeFrom base a) (no : OutcomeFrom base b) : OutcomeFrom base (if p then a else b) := by
  split <;> assumption

local macro "dc_zva_steps" base:ident ph:ident enc:ident shape:ident zero:ident : tactic =>
  `(tactic| repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | refine terminalBind $base _ _ ?_ (fun _ => ?_)
        | refine framedBind $base _ _ ?_ (fun _ => ?_))
    | (ev_head ite; first | apply terminalIte | apply framedIte)
    | (ev_head Pure.pure; first
        | exact framedPure _ _ $ph
        | exact fun s same => (framedPure _ _ $ph s same).1)
    | (ev_head ArmFull.readReg; exact framedRead _ _ $ph)
    | (ev_head EL2Enabled; exact framedEL2Enabled _ $ph)
    | (ev_head HaveEL; exact framedHaveEL _ _ $ph)
    | (ev_head X_read; exact framedXRead _ _ $ph)
    | (ev_head IsFeatureImplemented; exact framedFeature _ _ $ph)
    | (ev_head AArch64_MemZero; exact $zero _)
    | (ev_head AArch64_SystemAccessTrap; intro s same; first
        | exact (systemPhaseTrap $base EL1 $ph $enc $shape (Or.inl rfl) s same).1
        | exact (systemPhaseTrap $base EL2 $ph $enc $shape (Or.inr (Or.inl rfl)) s same).1
        | exact (systemPhaseTrap $base EL3 $ph $enc $shape (Or.inr (Or.inr rfl)) s same).1))

private theorem dcZvaSourceOfMemZero (base : State) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base)
    (zero : ∀ value, OutcomeFrom base (AArch64_MemZero value .CacheType_Data)) :
    OutcomeFrom base
      (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc base.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4 rt.toNat) := by
  unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
  dc_zva_steps base phase latch shape zero

/-- The selected DC ZVA SYS instruction composes its real privilege traps
with the outcome of the byte-zeroing operation reached on the ordinary path. -/
private theorem gb10_sysDcZva_execute_of_memZero (x : Sys.Fields) (s : State)
    (selected : Sys.DcZva x) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s)
    (zero : ∀ value t, t.regs = s.regs → DecoderOutcome (AArch64_MemZero value .CacheType_Data) t) :
    DecoderOutcome (Sys.execute x) s := by
  obtain ⟨o1, cn, cm, o2⟩ := selected
  unfold Sys.execute
  rw [o1, cn, cm, o2]
  exact dcZvaSourceOfMemZero s x.rt phase latch shape zero s rfl


private theorem zeroByteRuns (ad : AddressDescriptor) (acc : AccessDescriptor) (s : State) :
    ∃ status t, PhysMemWrite ad 1 acc none (0#8) s = .ok status t ∧
      IsFault__2 status = false ∧ t.regs = s.regs := by
  let uart := (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
    Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE))
  cases h : uart with
  | false =>
    obtain ⟨status, t, actual, good, _, frame, _⟩ :=
      IsaWitness.Std.Mem.Store.physMemWrite_run ad 1 acc (0#8) s rfl h
    exact ⟨status, t, actual, good, frame⟩
  | true =>
    refine ⟨CreatePhysMemRetStatus Fault.Fault_None, s, ?_, rfl, rfl⟩
    simp only [PhysMemWrite, Nat.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    change (if uart then (pure (CreatePhysMemRetStatus Fault.Fault_None) : SailM PhysMemRetStatus) else _) s = _
    rw [h]
    rfl

private theorem framedAssert (base : State) (guard : Bool) (message : String)
    (phase : CycleExecReady base) : FramedAction base (ArmFull.assert guard message) := by
  apply ofFrame _ _ phase
  · intro t
    cases guard <;> rfl
  · intro t e u actual
    cases guard <;> cases actual


private theorem memZeroOfData (base : State) (value : BitVec 64) (phase : CycleExecReady base)
    (store : ∀ n : Nat, OutcomeFrom base (do
      let acc ← CreateAccDescDCZero false true
      AArch64_DataMemZero value (Align_bits value n) acc n)) :
    OutcomeFrom base (AArch64_MemZero value .CacheType_Data) := by
  unfold AArch64_MemZero
  simp only [show (CacheType.CacheType_Data == CacheType.CacheType_Tag) = false from rfl,
    show (CacheType.CacheType_Data == CacheType.CacheType_Data_Tag) = false from rfl,
    show (CacheType.CacheType_Data == CacheType.CacheType_Data) = true from rfl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | exact store _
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


open IsaWitness.Std.Translate.Proof

private theorem normalFrameOutcome {α : Type} {action : SailM α} {s : State}
    (phase : CycleExecReady s) (runs : Runs action s (fun _ t => t.regs = s.regs)) :
    DecoderOutcome action s := by
  obtain ⟨value, t, actual, frame⟩ := runs
  exact cycleDecodeOutcome_of_ok actual (Decode.cycleExecReady_sameRegs frame phase)

private theorem dataZeroOfTranslation (value va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (s : State) (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (translate : ∀ t, t.regs = s.regs →
      DecoderOutcome (AArch64_TranslateAddress va acc true n) t ∧
      ∀ ad u, AArch64_TranslateAddress va acc true n t = .ok ad u →
        ThisInstrA64 u.regs ∧ MatchesChipFull gb10 u.regs ∧ (IsFault ad = true →
          TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false)) :
    DecoderOutcome (AArch64_DataMemZero value va acc n) s := by
  let draw : SailM PhysMemRetStatus := do undefined_PhysMemRetStatus (← occLabel 1677) ()
  have drawn : FrameOk draw := FrameOk.bind (FrameOk.occ 1677) IsaWitness.Std.Mem.Store.FrameOk.undefPMRS
  obtain ⟨status, t, drawRun, frame⟩ := drawn s
  have phaseT := Decode.cycleExecReady_sameRegs frame.1 phase
  have tagOff (u : State) (same : u.regs = s.regs) (tag : Bool) :
      (do let mte ← HaveMTE2Ext (); pure (mte && tag) : SailM Bool) u = .ok false u := by
    have mte : HaveMTE2Ext () u = .ok false u := by
      rw [HaveMTE2Ext, feature_run, same, gb10_no_mte2 matched]
    rw [bind_okS mte]
    rfl
  unfold AArch64_DataMemZero
  refine decoderOutcome_of_eq (bind_okS drawRun) ?_
  refine decoderOutcome_of_eq (bind_okS (tagOff t frame.1 acc.tagaccess)) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine decoderOutcome_of_eq (bind_okS (tagOff t frame.1 acc.tagchecked)) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  obtain ⟨trans, finish⟩ := translate t frame.1
  refine decoderOutcome_bind _ _ t trans ?_
  intro ad u actual live
  obtain ⟨enc, matched, shapeFault⟩ := finish ad u actual
  by_cases fault : IsFault ad = true
  · obtain ⟨fs, access⟩ := shapeFault fault
    have none : (bne ad.fault.statuscode Fault.Fault_None) = true := fault
    have debug : IsDebugException ad.fault = pure (ad.fault.statuscode == Fault.Fault_Debug) := by
      unfold IsDebugException
      simp only [none]
      rfl
    have raises (address : BitVec 64) := gb10_dataAbort_outcome address ad.fault u live fs access enc matched
    simp only [fault, ↓reduceIte, debug, pure_bind]
    split
    · obtain ⟨out, performed, epilogue⟩ := raises va
      refine decoderOutcome_of_eq (t := u)
        (q := fun _ => (.error (.User (.Error_ExceptionTaken ())) out :
          EStateM.Result (Sail.Error ArmFull.exception) State Unit)) ?_ ?_
      · simp only [bind, EStateM.bind, performed]
      · exact cycleDecodeOutcome_of_taken rfl epilogue
    · obtain ⟨out, performed, epilogue⟩ := raises value
      refine decoderOutcome_of_eq (t := u)
        (q := fun _ => (.error (.User (.Error_ExceptionTaken ())) out :
          EStateM.Result (Sail.Error ArmFull.exception) State Unit)) ?_ ?_
      · simp only [bind, EStateM.bind, performed]
      · exact cycleDecodeOutcome_of_taken rfl epilogue
  · simp only [fault]
    have tme : HaveTME () u = .ok false u := by
      rw [HaveTME, feature_run, gb10_no_tme matched]
    refine decoderOutcome_of_eq (bind_okS tme) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine decoderOutcome_bind _ _ u (normalFrameOutcome live ?_) ?_
    · apply Runs.bind
      refine (IsaWitness.Std.Mem.Store.runs_forIn_bounds n _ (fun _ _ q => q.regs = u.regs) ?_ _ _ rfl rfl).mono ?_
      · intro i _ b q regs
        obtain ⟨desc, prior⟩ := b
        obtain ⟨result, z, write, clean, sameZ⟩ := zeroByteRuns desc acc q
        have tags : HaveMTE2Ext () q = .ok false q := by
          rw [HaveMTE2Ext, feature_run, regs, gb10_no_mte2 matched]
        have noTags : (do let mte ← HaveMTE2Ext (); pure (mte && acc.tagchecked) : SailM Bool) q =
            .ok false q := by
          rw [bind_okS tags]
          rfl
        let next := {desc with paddress := {desc.paddress with address := BitVec.addInt desc.paddress.address 1}}
        refine ⟨.yield (next, result), z, ?_, ⟨_, rfl, sameZ.trans regs⟩⟩
        rw [bind_okS noTags]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show Zeros (n := 8) = 0#8 from rfl, bind_okS write]
        simp [clean, next, pure, EStateM.pure]
      · intro b q regs
        exact ⟨b, q, rfl, regs⟩
    · intro _ final _ finalReady
      exact cycleDecodeOutcome_of_ok rfl finalReady


open IsaWitness.Std.Mem

private noncomputable def zeroDescriptor (s : State) : AccessDescriptor :=
  { newAccDescGPR0 (adDraw s) s.regs with
    acctype := .AccessType_DCZero
    write := true
    pan := true
    tagchecked := true }

theorem gb10_dcZeroDescriptor_run (s : State) (phase : CycleExecReady s) (shape : VheWitnessShape s) :
    Runs (CreateAccDescDCZero false true) s (fun acc t => t.regs = s.regs ∧
      acc.acctype = .AccessType_DCZero ∧ acc.el = EL0 ∧
      acc.ss = .SS_NonSecure ∧ acc.tagaccess = false) := by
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
  refine ⟨zeroDescriptor s, t3, ?_, frame3, rfl, user.el0, ?_, rfl⟩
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


/-- The actual DC ZVA descriptor's translation outcome. On a normal return,
the latch and profile remain available, and a fault descriptor supplies the
fields consumed by routed data-abort entry. -/
def DcZvaTranslation (base : State) : Prop :=
  ∀ (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (t : State), t.regs = base.regs →
    (∃ before after, before.regs = base.regs ∧ CreateAccDescDCZero false true before = .ok acc after) →
    let action := AArch64_TranslateAddress va acc true size
    DecoderOutcome action t ∧
      ∀ ad u, action t = .ok ad u →
        ThisInstrA64 u.regs ∧ MatchesChipFull gb10 u.regs ∧
          (IsFault ad = true →
            TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false)

private theorem vheShapeOfRegs {s t : State} (same : t.regs = s.regs)
    (shape : VheWitnessShape s) : VheWitnessShape t :=
  ⟨same.symm ▸ shape.hardware, same.symm ▸ shape.hcr, same.symm ▸ shape.tcr,
    same.symm ▸ shape.sctlr, same.symm ▸ shape.mair, fun bits found => same.symm ▸ shape.scr bits found⟩

private theorem memZeroOfTranslation (base : State) (value : BitVec 64)
    (phase : CycleExecReady base) (shape : VheWitnessShape base)
    (translate : DcZvaTranslation base) :
    OutcomeFrom base (AArch64_MemZero value .CacheType_Data) := by
  apply memZeroOfData base value phase
  intro n s same
  have phaseS := Decode.cycleExecReady_sameRegs same phase
  have shapeS := vheShapeOfRegs same shape
  obtain ⟨acc, after, created, kept, _, _, _, _⟩ := gb10_dcZeroDescriptor_run s phaseS shapeS
  refine decoderOutcome_of_eq (bind_okS created) ?_
  have sameAfter := kept.trans same
  refine dataZeroOfTranslation value (Align_bits value n) acc n after
    (Decode.cycleExecReady_sameRegs sameAfter phase) (vheShapeOfRegs sameAfter shape).hardware.full ?_
  intro t sameT
  exact translate _ n acc t (sameT.trans sameAfter) ⟨s, after, same, created⟩

/-- A DC ZVA execution receipt from the actual translation cut of the
byte-zeroing branch, including both the system trap and BTI edges. -/
theorem gb10_sysDcZva_selected_of_translation {real : Type} [SailReal real]
    (x : Sys.Fields) (s : State) (selected : Sys.DcZva x)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (translate : let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      DcZvaTranslation after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_decoderOutcome_of_execute x s ready phase latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have phaseAfter := cycleExecReady_see s Sys.form.seeIndex phase
  have latchAfter : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have shapeAfter := vheShape_sysSee s shape
  exact gb10_sysDcZva_execute_of_memZero x after selected phaseAfter latchAfter shapeAfter
    (fun value => memZeroOfTranslation after value phaseAfter shapeAfter translate)



end IsaWitness.Chip.GB10
end
