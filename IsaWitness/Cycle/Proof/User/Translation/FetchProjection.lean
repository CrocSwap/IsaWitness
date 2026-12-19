/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

@[expose] public noncomputable section

/-! # User Lane L3A (M8): `FetchProjection` — state/register/cfg/events frame across `ReachFetch` -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Translate
open IsaWitness.ModelIface.Arch.S3Fetch

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

private theorem answers_same' {α : Type} {q : SailM α} {s t : State} {v : α}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (he : t.events = s.events) (h : Debug.Answers q s v) : Debug.Answers q t v :=
  fun u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩

private theorem off_same' {s t : State} (h : Debug.Off s) (hs : Drive.Same s t) :
    Debug.Off t :=
  ⟨hs.1 ▸ h.mdscr,
   ⟨let ⟨w, ha, h1, h2, h3⟩ := h.noHalt.edscr
    ⟨w, answers_same' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ha, h1, h2, h3⟩,
    answers_same' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.noHalt.edeccr,
    hs.1 ▸ h.noHalt.edecr⟩,
   answers_same' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.speOff,
   hs.1 ▸ h.speIdle,
   hs.1 ▸ answers_same' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.brbeOff⟩

private theorem same_trans' {s t u : State} (h1 : Drive.Same s t) (h2 : Drive.Same t u) :
    Drive.Same s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem cycleDraws_same' {s s0 : State} {req : InterruptReq} (hoff : Debug.Off s)
    (hd : cycleDraws s = .ok req s0) : Drive.Same s s0 := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  obtain ⟨u, hu, hsame⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, hu2, hsame2⟩ := hw u hsame
  have hH : ∃ u', Halted () s = .ok false u' ∧ Drive.Same s u' := by
    unfold Halted
    rcases hst with h1 | h2
    · refine ⟨u, ?_, hsame⟩
      simp only [bind, EStateM.bind, hu, h1, beq_self_eq_true, ite_true, pure, EStateM.pure,
        Bool.not_true]
    · refine ⟨u2, ?_, same_trans' hsame hsame2⟩
      simp only [bind, EStateM.bind, hu, h2, show (2#6 == 1#6) = false from rfl,
        Bool.false_eq_true, ite_false, hu2, beq_self_eq_true, pure, EStateM.pure, Bool.not_true]
  obtain ⟨u', hH, hsame'⟩ := hH
  unfold cycleDraws undefined_InterruptReq at hd
  simp only [bind, EStateM.bind, PreSail.undefined_bool_at, PreSail.chooseAt,
    EStateM.get, get, getThe, MonadStateOf.get, hH, pure, EStateM.pure] at hd
  have hEq : s0 = u' := (EStateM.Result.ok.inj hd).2.symm
  subst hEq
  exact hsame'

private theorem resetCheck_eq' {s1 s2 : State} (hbtt : BttNotReset s1.regs)
    (hr : resetCheck s1 = .ok () s2) : s2 = s1 := by
  unfold resetCheck at hr
  have hne : (s1.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    cases h : s1.regs.Branchtypetaken <;> first | rfl | exact absurd h hbtt
  simp only [bind, EStateM.bind, PreSail.readReg_apply, readReg, Register.Branchtypetaken,
    hne, Bool.false_eq_true, ite_false, pure, EStateM.pure] at hr
  exact (EStateM.Result.ok.inj hr).2.symm

private theorem userPrefix_eq' [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {s2 s3 : State} {drawn : __InstrEnc × BitVec 32} (hz : EdesrZero s2.regs)
    (hp : userPrefix s2 = .ok drawn s3) : s3 = setReg pipeReg () s2 := by
  have hedscr : EDSCR_read () s2 = .ok (Exception.edscrB s2.regs) s2 := rfl
  have hpw := hF.pipeWrite_run s2
  have hz' : Register.EDESR.get (setReg pipeReg () s2).regs = 0#32 := hz
  have hisz : (!IsZero (Register.EDESR.get (setReg pipeReg () s2).regs)) = false := by
    rw [hz']; decide
  unfold userPrefix at hp
  simp only [bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, hedscr, hpw, PreSail.readReg_apply,
    readReg, hisz, Bool.false_eq_true, ite_false, pure, EStateM.pure] at hp
  exact (EStateM.Result.ok.inj hp).2.symm

private theorem userFetchAddr_eq' [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {s3 s4 : State} {addr : BitVec 64} (ha64 : s3.regs.PSTATE.nRW = 0#1)
    (ha : userFetchAddr s3 = .ok addr s4) :
    s4 = setReg Register.ShouldAdvanceSS true (setReg Register.ShouldAdvanceIT false s3) := by
  unfold userFetchAddr at ha
  have hb : ((s3.regs.PSTATE.nRW == 1#1) = true) = False := by simp [ha64]
  simp only [bind, EStateM.bind, PreSail.readReg_apply, readReg, Register.PSTATE,
    pure, EStateM.pure, hb, ite_false, writeReg, PreSail.writeReg,
    hF.thisInstrAddr64_run] at ha
  exact (EStateM.Result.ok.inj ha).2.symm

theorem reachFetch_frame
    [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [hInt : IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s4 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : S3HypG canon inv s c acc) (hreach : ReachFetch s s4 drawn) :
    ∃ v : BitVec 32,
      s4.regs = (setReg Register.ShouldAdvanceSS true
        (setReg Register.ShouldAdvanceIT false (setReg Register._EDSCR v s))).regs ∧
      s4.mem = s.mem ∧ s4.events = s.events ∧ ∀ va, cfgAt s4 va = cfgAt s va := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
  have hSame0 : Drive.Same s s0 := cycleDraws_same' H.ready.cfg.debugOff hdraws
  have hUser0 : Debug.UserCtx s0 :=
    { el0 := hSame0.1 ▸ H.ready.el0
      aarch64 := hSame0.1 ▸ H.ready.aarch64
      aa64el0 := hSame0.1 ▸ H.ready.aa64el0
      noAArch32Above := hSame0.1 ▸ H.ready.noAArch32Above
      securityEncoding := hSame0.1 ▸ H.ready.securityEncoding
      pmuCounters := hSame0.1 ▸ H.ready.census.pmuCounters }
  have hOff0 : Debug.Off s0 := off_same' H.ready.cfg.debugOff hSame0
  obtain ⟨entryCfg, noNmi, noTme, ras⟩ := H.intCfg
  have hEdscrS : EdscrOk s := hSync.edscrOk_of_off s H.ready.cfg.debugOff
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈
      ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hSame0.1]; exact hEdscrS
  have hSame01 : Drive.Same s0 s1 := by
    rcases hInt.takePendingInterrupts_transported_arch s0 req hUser0 hOff0
        (hSame0.1 ▸ entryCfg) (hSame0.1 ▸ noNmi) (hSame0.1 ▸ noTme) (hSame0.1 ▸ ras) hEdscr0 with
      ⟨t, ht, hst⟩ | ⟨t, _, _, _, ht, _⟩
    · have heq : s1 = t := (EStateM.Result.ok.inj (hpend.symm.trans ht)).2
      exact heq ▸ hst
    · rw [hpend] at ht; cases ht
  have hSame1 : Drive.Same s s1 := same_trans' hSame0 hSame01
  have hs2 : s2 = s1 := resetCheck_eq' (hSame1.1 ▸ H.hnoReset) hreset
  subst s2
  have hs3 : s3 = setReg pipeReg () s1 :=
    userPrefix_eq' (hSame1.1 ▸ H.ready.cfg.cycleReady.edesrZero) hpref
  have hs4 : s4 = setReg Register.ShouldAdvanceSS true (setReg Register.ShouldAdvanceIT false s3) :=
    userFetchAddr_eq'
      (by rw [hs3]; change s1.regs.PSTATE.nRW = 0#1; rw [hSame1.1]; exact H.ready.aarch64) haddr
  let vEd := _update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1
  have hRegs4 : s4.regs = (setReg Register.ShouldAdvanceSS true
      (setReg Register.ShouldAdvanceIT false (setReg Register._EDSCR vEd s))).regs := by
    rw [hs4, hs3]; simp only [pipeReg, hSame1.1, vEd]
  refine ⟨vEd, hRegs4, ?_, ?_, ?_⟩
  · rw [hs4, hs3]; exact hSame1.2.1
  · rw [hs4, hs3]; exact hSame1.2.2.2
  · exact fun va => hF.cfgAt_pref s s4 _ va hRegs4

theorem projRegs_of_reachFetch
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s4 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : S3HypG canon inv s c acc) (hreach : ReachFetch s s4 drawn) :
    projRegs s4 = projRegs s := by
  obtain ⟨v, hRegs4, -, -, -⟩ := reachFetch_frame H hreach
  unfold projRegs
  rw [hRegs4]
  rfl

theorem events_of_reachFetch
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s4 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : S3HypG canon inv s c acc) (hreach : ReachFetch s s4 drawn) :
    s4.events = s.events :=
  (reachFetch_frame H hreach).choose_spec.2.2.1

end IsaWitness.Cycle.Proof.User.Translation
