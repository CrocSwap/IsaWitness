/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Arch.Interface.S3ReachEsb
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachEsbA
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachEsbMem
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception.Drive (Same)
open IsaWitness.Std.Kit.Core
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

namespace IsaWitness.ModelIface.Arch.S3ReachEsb
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

private theorem bind_ok_elim {α β : Type} {m : SailM α} {f : α → SailM β} {s t : State} {b : β}
    (h : (m >>= f) s = .ok b t) : ∃ a u, m s = .ok a u ∧ f a u = .ok b t := by
  change EStateM.bind m f s = .ok b t at h
  cases hm : m s with
  | ok a u =>
    rw [EStateM.bind, hm] at h
    exact ⟨a, u, rfl, h⟩
  | error e u =>
    rw [EStateM.bind, hm] at h
    cases h

private theorem ok_preserves {α γ : Type} {p : State → γ} {m : SailM α} {s t : State} {v : α}
    (hp : SuccessFrame.Preserves p m) (h : m s = .ok v t) : p t = p s :=
  hp s v t h

private theorem undef_bool_regs {l : ChoiceLabel} {s u : State} {v : Bool}
    (h : undefined_bool_at l () s = .ok v u) : u.regs = s.regs := by
  have := (EStateM.Result.ok.inj h).2; rw [← this]

private theorem undef_bv_regs {l : ChoiceLabel} {n : Nat} {s u : State} {v : BitVec n}
    (h : undefined_bitvector_at l n s = .ok v u) : u.regs = s.regs := by
  have := (EStateM.Result.ok.inj h).2; rw [← this]

private theorem undef_enc_regs {l : ChoiceLabel} {s u : State} {v : __InstrEnc}
    (h : undefined___InstrEnc l () s = .ok v u) : u.regs = s.regs := by
  have := (EStateM.Result.ok.inj h).2; rw [← this]

private theorem undef_irq_regs {l : ChoiceLabel} {s u : State} {v : InterruptReq}
    (h : undefined_InterruptReq l () s = .ok v u) : u.regs = s.regs := by
  have := (EStateM.Result.ok.inj h).2; rw [← this]

private theorem readReg_eq {α : Type} {r : RegisterRef Regs α} {s u : State} {v : α}
    (h : readReg r s = .ok v u) : v = r.get s.regs ∧ u = s :=
  ⟨(EStateM.Result.ok.inj h).1.symm, (EStateM.Result.ok.inj h).2.symm⟩

private theorem esbProj_of_regs {s t : State} (h : t.regs = s.regs) : esbProj t = esbProj s := by
  unfold esbProj esbProjNoEdscr; rw [h]

private theorem esbProj2_of_regs {s t : State} (h : t.regs = s.regs) :
    esbProj2 t = esbProj2 s := by
  unfold esbProj2; rw [h]

private theorem cycleDraws_esb {s s0 : State} {req : InterruptReq}
    (h : cycleDraws s = .ok req s0) : esbProj s0 = esbProj s := by
  unfold cycleDraws at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have hu3 : u3 = s0 := (EStateM.Result.ok.inj h).2
  have e1 : esbProj u1 = esbProj s := esbProj_of_regs (undef_bool_regs h1)
  have e2 : esbProj u2 = esbProj u1 := ok_preserves (halted_esb ()) h2
  have e3 : esbProj u3 = esbProj u2 := esbProj_of_regs (undef_irq_regs h3)
  rw [← hu3]
  exact e3.trans (e2.trans e1)

private theorem resetCheck_esb {s1 s2 : State} (hbtt : BttNotReset s1.regs)
    (h : resetCheck s1 = .ok () s2) : s2 = s1 := by
  unfold resetCheck at h
  obtain ⟨w, u1, h1, h⟩ := bind_ok_elim h
  obtain ⟨hw, hu1⟩ := readReg_eq h1
  rw [hu1, hw] at h
  have hne : (Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) = false := by
    change (s1.regs.Branchtypetaken == BranchType.BranchType_RESET) = false
    cases hb : s1.regs.Branchtypetaken <;> first | rfl | exact absurd hb hbtt
  rw [hne] at h
  exact (EStateM.Result.ok.inj h).2.symm

private theorem edscr_read_regs {s u : State} {v : BitVec 32}
    (h : EDSCR_read () s = .ok v u) : u.regs = s.regs := by
  unfold EDSCR_read at h
  have := (EStateM.Result.ok.inj h).2; rw [← this]


private theorem takePending_false_same (req : InterruptReq) (s0 s1 : State)
    (hu : Debug.UserCtx s0) (htme : featureAt s0.regs .FEAT_TME = false)
    (h : TakePendingInterrupts req s0 = .ok false s1) : Same s0 s1 := by
  obtain ⟨Y, s', hSame, hEq, hY⟩ :=
    IsaWitness.Std.Exception.IntHookEl0.interruptHook_el0 req s0 hu htme
  rw [hEq] at h
  rcases hY with rfl | ⟨E, _, rfl⟩
  · cases h; exact hSame
  · cases hE : E s' with
    | error e t => simp [Bind.bind, EStateM.bind, hE] at h
    | ok v t => simp [Bind.bind, EStateM.bind, hE, pure, EStateM.pure] at h

private theorem intdis_pipe (r : Regs) :
    _get_EDSCR_Type_INTdis (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) =
      _get_EDSCR_Type_INTdis (Register._EDSCR.get r) := by
  unfold _get_EDSCR_Type_INTdis _update_EDSCR_Type_PipeAdv IsaWitness.Std.Exception.edscrB
    Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange' Sail.BitVec.extractLsb
  ext i hi
  rcases i with _ | _ | i <;> simp_all <;> omega

private theorem userPrefix_esb {s2 s3 : State} {drawn : __InstrEnc × BitVec 32}
    (hedesr : EdesrZero s2.regs) (h : userPrefix s2 = .ok drawn s3) :
    esbProjNoEdscr s3 = esbProjNoEdscr s2 ∧
    _get_EDSCR_Type_INTdis (s3.regs.bank_BitVec_32 ._EDSCR) =
      _get_EDSCR_Type_INTdis (s2.regs.bank_BitVec_32 ._EDSCR) := by
  unfold userPrefix at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  obtain ⟨w0, u3, h3, h⟩ := bind_ok_elim h
  obtain ⟨_, u4, h4, h⟩ := bind_ok_elim h
  obtain ⟨w1, u5, h5, h⟩ := bind_ok_elim h
  have e1 : u1.regs = s2.regs := undef_enc_regs h1
  have e2 : u2.regs = u1.regs := undef_bv_regs h2
  have h3' := h3
  rw [IsaWitness.Std.Exception.edscr_read_run] at h3'
  obtain ⟨hw0, hu3⟩ := EStateM.Result.ok.inj h3'
  have e4no : esbProjNoEdscr u4 = esbProjNoEdscr u3 := ok_preserves (edscrWrite_esbNoEdscr _) h4
  have e4ed : _get_EDSCR_Type_INTdis (u4.regs.bank_BitVec_32 ._EDSCR) =
      _get_EDSCR_Type_INTdis (u3.regs.bank_BitVec_32 ._EDSCR) := by
    unfold EDSCR_write at h4
    have hu4 := (EStateM.Result.ok.inj h4).2
    rw [← hu4, ← hw0, ← hu3, e2, e1]
    change _get_EDSCR_Type_INTdis
      ((s2.regs.bank_BitVec_32.set ._EDSCR
        (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s2.regs) 1#1)) ._EDSCR) = _
    simp only [RegMap.set_same]
    exact intdis_pipe s2.regs
  obtain ⟨hw1, hu5⟩ := readReg_eq h5
  have e40 : esbProjNoEdscr u4 = esbProjNoEdscr s2 := by
    rw [e4no, ← hu3]; unfold esbProjNoEdscr; rw [e2, e1]
  have hed : w1 = 0#32 := by
    rw [hw1]
    exact (congrArg (fun p => p.2.2.2.2.1) e40).trans
      (show s2.regs.bank_BitVec_32 .EDESR = 0#32 from hedesr)
  rw [hu5, hed] at h
  have h0 : (!IsZero (0#32 : BitVec 32)) = false := by decide
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  have hu4 : u4 = s3 := (EStateM.Result.ok.inj h).2
  rw [← hu4]
  exact ⟨e40, by rw [e4ed, ← hu3, e2, e1]⟩

private theorem userFetchAddr_esb {s3 s4 : State} {pc : BitVec 64}
    (h : userFetchAddr s3 = .ok pc s4) : esbProj s4 = esbProj s3 := by
  unfold userFetchAddr at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have e1 : esbProj u1 = esbProj s3 := by
    obtain ⟨ps, ua, ha', h1'⟩ := bind_ok_elim h1
    obtain ⟨_, hua⟩ := readReg_eq ha'
    rw [hua] at h1'
    simp only [pure_bind] at h1'
    by_cases hnrw : (ps.nRW == 1#1) = true
    · simp only [hnrw] at h1'
      obtain ⟨_, ub, hb', h1''⟩ := bind_ok_elim h1'
      obtain ⟨_, hub⟩ := readReg_eq hb'
      rw [hub] at h1''
      have hu1 := (EStateM.Result.ok.inj h1'').2; rw [← hu1]
    · simp only [hnrw] at h1'
      have hu1 := (EStateM.Result.ok.inj h1').2; rw [← hu1]
  have e2 : esbProj u2 = esbProj u1 := by
    have := (EStateM.Result.ok.inj h2).2; rw [← this]; rfl
  have e3 : esbProj u3 = esbProj u2 := by
    have := (EStateM.Result.ok.inj h3).2; rw [← this]; rfl
  have e4 : esbProj s4 = esbProj u3 := ok_preserves (thisInstrAddr_esb ()) h
  exact e4.trans (e3.trans (e2.trans e1))

private theorem setBTypeCompat_esb2 {b : Bool} {s u : State} {v : Unit}
    (h : SetBTypeCompatible b s = .ok v u) : esbProj2 u = esbProj2 s := by
  unfold SetBTypeCompatible at h
  have := (EStateM.Result.ok.inj h).2; rw [← this]; rfl

private theorem pcRead_regs {s u : State} {v : BitVec 64}
    (h : PC_read () s = .ok v u) : u.regs = s.regs := by
  unfold PC_read at h
  have := (EStateM.Result.ok.inj h).2; rw [← this]

private theorem fetchInstr_a64_esb {pc : BitVec 64} {s4 sF : State} {w : BitVec 32}
    (h : (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) :
    esbProj2 sF = esbProj2 s4 := by
  unfold __FetchInstr at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  have e1 : esbProj2 u1 = esbProj2 s4 := esbProj2_of_regs (undef_bv_regs h1)
  clear h1
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  have e2 : esbProj2 u2 = esbProj2 u1 := esbProj2_of_regs (undef_bv_regs h2)
  clear h2
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have e3 : esbProj2 u3 = esbProj2 u2 := esbProj2_of_regs (undef_bool_regs h3)
  clear h3
  obtain ⟨_, u4, h4, h⟩ := bind_ok_elim h
  have e4 : esbProj2 u4 = esbProj2 u3 := esbProj2_of_regs (undef_enc_regs h4)
  clear h4
  obtain ⟨_, u5, h5, h⟩ := bind_ok_elim h
  have e5 : esbProj2 u5 = esbProj2 u4 := esbProj2_of_regs (undef_bv_regs h5)
  clear h5
  obtain ⟨acc, u6, h6, h⟩ := bind_ok_elim h
  have e6 : esbProj2 u6 = esbProj2 u5 := ok_preserves (createAcc_esb ()) h6
  clear h6
  obtain ⟨_, u7, h7, h⟩ := bind_ok_elim h
  have e7 : esbProj2 u7 = esbProj2 u6 := setBTypeCompat_esb2 h7
  clear h7
  obtain ⟨_, u8, h8, h⟩ := bind_ok_elim h
  have e8 : esbProj2 u8 = esbProj2 u7 := ok_preserves (checkSS_esb ()) h8
  clear h8
  obtain ⟨ps, u9, h9, h⟩ := bind_ok_elim h
  have e9 : esbProj2 u9 = esbProj2 u8 := by rw [(readReg_eq h9).2]
  clear h9
  have ePre : esbProj2 u9 = esbProj2 s4 :=
    e9.trans (e8.trans (e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1)))))))
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9
  by_cases hnrw : (ps.nRW == 0#1) = true
  · simp only [hnrw] at h
    obtain ⟨_, u10, h10, h⟩ := bind_ok_elim h
    have e10 : esbProj2 u10 = esbProj2 u9 := ok_preserves (checkPC_esb ()) h10
    clear h10
    obtain ⟨pc1, u11, h11, h⟩ := bind_ok_elim h
    have e11 : esbProj2 u11 = esbProj2 u10 := esbProj2_of_regs (pcRead_regs h11)
    clear h11
    obtain ⟨_, u12, h12, h⟩ := bind_ok_elim h
    have e12 : esbProj2 u12 = esbProj2 u11 := ok_preserves (memSingleRead_esb pc1 4 acc true) h12
    clear h12
    obtain ⟨_, u13, h13, h⟩ := bind_ok_elim h
    have e13 : esbProj2 u13 = esbProj2 u12 := ok_preserves (checkIll_esb ()) h13
    clear h13
    have hu13 : u13 = sF := (EStateM.Result.ok.inj h).2
    rw [← hu13]
    exact e13.trans (e12.trans (e11.trans (e10.trans ePre)))
  · simp only [hnrw] at h
    obtain ⟨_, _, _, h⟩ := bind_ok_elim h
    obtain ⟨ps3, _, _, h⟩ := bind_ok_elim h
    obtain ⟨⟨enc, _⟩, _, hEnc, h⟩ := bind_ok_elim h
    obtain ⟨_, _, _, h⟩ := bind_ok_elim h
    have hEq : enc = .__A64 := congrArg Prod.fst (EStateM.Result.ok.inj h).1
    clear h
    by_cases ht : (ps3.T == 1#1) = true
    · simp only [ht] at hEnc
      obtain ⟨hw1, _, _, hEnc⟩ := bind_ok_elim hEnc
      by_cases ht16 : ((Sail.BitVec.extractLsb hw1 15 11).toNat <b (29#5).toNat) = true
      · simp only [ht16] at hEnc
        have hne : enc = .__T16 := congrArg Prod.fst (EStateM.Result.ok.inj hEnc).1.symm
        rw [hEq] at hne; cases hne
      · simp only [ht16] at hEnc
        obtain ⟨_, _, _, hEnc⟩ := bind_ok_elim hEnc
        have hne : enc = .__T32 := congrArg Prod.fst (EStateM.Result.ok.inj hEnc).1.symm
        rw [hEq] at hne; cases hne
    · simp only [ht] at hEnc
      obtain ⟨_, _, _, hEnc⟩ := bind_ok_elim hEnc
      have hne : enc = .__A32 := congrArg Prod.fst (EStateM.Result.ok.inj hEnc).1.symm
      rw [hEq] at hne; cases hne

private theorem userMid_a64_esb {w : BitVec 32} {sF sX : State}
    (h : userMid .__A64 w sF = .ok () sX) : esbProj2 sX = esbProj2 sF := by
  unfold userMid at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  have e1 : esbProj2 u1 = esbProj2 sF := by
    unfold __CheckForEmulatorTermination at h1
    obtain ⟨opt, ua, ha', h1'⟩ := bind_ok_elim h1
    obtain ⟨_, hua⟩ := readReg_eq ha'
    rw [hua] at h1'
    cases opt with
    | none =>
      have := (EStateM.Result.ok.inj h1').2; rw [← this]
    | some m =>
      dsimp only at h1'
      by_cases hm : (w == m) = true
      · simp only [hm] at h1'; cases h1'
      · simp only [hm] at h1'
        have := (EStateM.Result.ok.inj h1').2; rw [← this]
  clear h1
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  have e2 : esbProj2 u2 = esbProj2 u1 := ok_preserves (pmu_esb _) h2
  clear h2
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have e3 : esbProj2 u3 = esbProj2 u2 := by
    have := (EStateM.Result.ok.inj h3).2; rw [← this]; rfl
  clear h3
  obtain ⟨_, u4, h4, h⟩ := bind_ok_elim h
  have e4 : esbProj2 u4 = esbProj2 u3 := by
    have := (EStateM.Result.ok.inj h4).2; rw [← this]; rfl
  clear h4
  obtain ⟨_, u5, h5, h⟩ := bind_ok_elim h
  have e5 : esbProj2 u5 = esbProj2 u4 := by
    unfold __DefaultCond at h5
    obtain ⟨_, ua, ha', h5'⟩ := bind_ok_elim h5
    have hregs := undef_bv_regs ha'
    have hu5 := (EStateM.Result.ok.inj h5').2
    rw [← hu5]; exact esbProj2_of_regs hregs
  clear h5
  obtain ⟨_, u6, h6, h⟩ := bind_ok_elim h
  have e6 : esbProj2 u6 = esbProj2 u5 := by
    unfold __SetThisInstrDetails at h6
    obtain ⟨_, ua, ha', h6'⟩ := bind_ok_elim h6
    obtain ⟨_, ub, hb', h6''⟩ := bind_ok_elim h6'
    have ea : esbProj2 ua = esbProj2 u5 := by
      rw [← (EStateM.Result.ok.inj ha').2]; rfl
    have eb : esbProj2 ub = esbProj2 ua := by
      rw [← (EStateM.Result.ok.inj hb').2]; rfl
    have ec : esbProj2 u6 = esbProj2 ub := by
      rw [← (EStateM.Result.ok.inj h6'').2]; rfl
    exact ec.trans (eb.trans ea)
  clear h6
  have e7 : esbProj2 sX = esbProj2 u6 := ok_preserves (spePre_esb ()) h
  exact e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1)))))

theorem reachExec_esb_eq_pf {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hUser : Debug.UserCtx s) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hedesr : EdesrZero s.regs) (hbtt : BttNotReset s.regs)
    (hReach : ReachExec s sF sX drawn w) :
    sX.regs.PSTATE.A = s.regs.PSTATE.A ∧
    sX.regs.FeatureImpl = s.regs.FeatureImpl ∧
    Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs ∧
    Register.HCR_EL2.get sX.regs = Register.HCR_EL2.get s.regs ∧
    _get_EDSCR_Type_INTdis (Register._EDSCR.get sX.regs) =
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) := by
  obtain ⟨s4, ⟨req, s0, s1, s2, s3, hD, hTpi, hRst, hPre, hAddr⟩, hFetch, hMid⟩ := hReach
  have e0 : esbProj s0 = esbProj s := cycleDraws_esb hD
  have h0regs : s0.regs = s.regs := by
    unfold cycleDraws at hD
    obtain ⟨_, u1, h1, hD⟩ := bind_ok_elim hD
    obtain ⟨_, u2, h2, hD⟩ := bind_ok_elim hD
    obtain ⟨_, u3, h3, hD⟩ := bind_ok_elim hD
    have hu3 : u3 = s0 := (EStateM.Result.ok.inj hD).2
    have r1 := undef_bool_regs h1
    have r2 : u2.regs = u1.regs := by
      rw [IsaWitness.Std.halted_run] at h2
      exact congrArg (fun st : State => st.regs) (EStateM.Result.ok.inj h2).2.symm
    have r3 := undef_irq_regs h3
    rw [← hu3, r3, r2, r1]
  have hUser0 : Debug.UserCtx s0 :=
    ⟨h0regs ▸ hUser.el0, h0regs ▸ hUser.aarch64, h0regs ▸ hUser.noAArch32Above,
     h0regs ▸ hUser.securityEncoding, h0regs ▸ hUser.aa64el0, h0regs ▸ hUser.pmuCounters⟩
  have e1 := takePending_false_same req s0 s1 hUser0 (h0regs ▸ hNoTme) hTpi
  have h10 : s1.regs = s.regs := e1.1.trans h0regs
  have hbtt1 : BttNotReset s1.regs := by unfold BttNotReset at hbtt ⊢; rw [h10]; exact hbtt
  have hs2 : s2 = s1 := resetCheck_esb hbtt1 hRst
  rw [hs2] at hPre
  have hed1 : EdesrZero s1.regs := by unfold EdesrZero at hedesr ⊢; rw [h10]; exact hedesr
  obtain ⟨e3no, e3ed⟩ := userPrefix_esb hed1 hPre
  have e4 : esbProj s4 = esbProj s3 := userFetchAddr_esb hAddr
  have e4no : esbProjNoEdscr s4 = esbProjNoEdscr s := by
    have h43 : esbProjNoEdscr s4 = esbProjNoEdscr s3 := congrArg Prod.fst e4
    rw [h43, e3no]; unfold esbProjNoEdscr; rw [h10]
  have e4ed : _get_EDSCR_Type_INTdis (s4.regs.bank_BitVec_32 ._EDSCR) =
      _get_EDSCR_Type_INTdis (s.regs.bank_BitVec_32 ._EDSCR) := by
    have h43 : s4.regs.bank_BitVec_32 ._EDSCR = s3.regs.bank_BitVec_32 ._EDSCR :=
      congrArg Prod.snd e4
    rw [h43, e3ed, h10]
  have eF : esbProj2 sF = esbProj2 s4 := fetchInstr_a64_esb hFetch
  have eX : esbProj2 sX = esbProj2 sF := userMid_a64_esb hMid
  have eAll : esbProj2 sX = esbProj2 s4 := eX.trans eF
  refine ⟨(congrArg (fun p => p.1) eAll).trans (congrArg (fun p => p.1) e4no),
    (congrArg (fun p => p.2.1) eAll).trans (congrArg (fun p => p.2.1) e4no),
    (congrArg (fun p => p.2.2.1) eAll).trans (congrArg (fun p => p.2.2.1) e4no),
    (congrArg (fun p => p.2.2.2.1) eAll).trans (congrArg (fun p => p.2.2.2.1) e4no), ?_⟩
  have hEd : sX.regs.bank_BitVec_32 ._EDSCR = s4.regs.bank_BitVec_32 ._EDSCR :=
    congrArg (fun p => p.2.2.2.2.1) eAll
  change _get_EDSCR_Type_INTdis (sX.regs.bank_BitVec_32 ._EDSCR) =
    _get_EDSCR_Type_INTdis (s.regs.bank_BitVec_32 ._EDSCR)
  rw [hEd, e4ed]


/-- Exact register/memory/tag/event relation from cycle start `s` to pre-fetch state `s4`. -/
private theorem mdccsr_pipe_noop (r : Regs) :
    Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get r) 30 29
      (BitVec.slice (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) 29 2) =
    Register.MDCCSR_EL0.get r := by
  unfold _update_EDSCR_Type_PipeAdv IsaWitness.Std.Exception.edscrB
    Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  ext i hi
  by_cases h1 : i = 29
  · subst h1; simp [BitVec.slice]
  · by_cases h2 : i = 30
    · subst h2; simp [BitVec.slice]
    · simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
        BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
      by_cases hlt : i < 29
      · simp [hlt]
      · have hgt : 2 ≤ i - 29 := by omega
        have hfalse : ∀ (x : BitVec 2), x.getLsbD (i - 29) = false := fun x => by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hgt))
        simp [hlt, hfalse]

theorem reachFetch_s4_rel_pf {s s4 : State} {drawn : __InstrEnc × BitVec 32}
    (hUser : Debug.UserCtx s) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hedesr : EdesrZero s.regs) (hbtt : BttNotReset s.regs)
    (hRF : ReachFetch s s4 drawn) :
    s4.regs = s4Regs s.regs ∧ s4.mem = s.mem ∧ s4.tags = s.tags ∧ s4.events = s.events := by
  obtain ⟨req, s0, s1, s2, s3, hD, hTpi, hRst, hPre, hAddr⟩ := hRF
  have e0 : s0.regs = s.regs ∧ s0.mem = s.mem ∧ s0.tags = s.tags ∧ s0.events = s.events := by
    unfold cycleDraws at hD
    obtain ⟨_, u1, h1, hD⟩ := bind_ok_elim hD
    obtain ⟨_, u2, h2, hD⟩ := bind_ok_elim hD
    obtain ⟨_, u3, h3, hD⟩ := bind_ok_elim hD
    have hu3 : u3 = s0 := (EStateM.Result.ok.inj hD).2
    have r1 : u1.regs = s.regs ∧ u1.mem = s.mem ∧ u1.tags = s.tags ∧ u1.events = s.events := by
      have := (EStateM.Result.ok.inj h1).2; rw [← this]; exact ⟨rfl, rfl, rfl, rfl⟩
    have r2 : u2 = u1 := by
      rw [IsaWitness.Std.halted_run] at h2; exact (EStateM.Result.ok.inj h2).2.symm
    have r3 : u3.regs = u2.regs ∧ u3.mem = u2.mem ∧ u3.tags = u2.tags ∧ u3.events = u2.events := by
      have := (EStateM.Result.ok.inj h3).2; rw [← this]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [← hu3, r3.1, r3.2.1, r3.2.2.1, r3.2.2.2, r2]; exact r1
  have hUser0 : Debug.UserCtx s0 :=
    ⟨e0.1 ▸ hUser.el0, e0.1 ▸ hUser.aarch64, e0.1 ▸ hUser.noAArch32Above,
     e0.1 ▸ hUser.securityEncoding, e0.1 ▸ hUser.aa64el0, e0.1 ▸ hUser.pmuCounters⟩
  have e1 := takePending_false_same req s0 s1 hUser0 (e0.1 ▸ hNoTme) hTpi
  have h10r : s1.regs = s.regs := e1.1.trans e0.1
  have h10m : s1.mem = s.mem := e1.2.1.trans e0.2.1
  have h10t : s1.tags = s.tags := e1.2.2.1.trans e0.2.2.1
  have h10e : s1.events = s.events := e1.2.2.2.trans e0.2.2.2
  have hbtt1 : BttNotReset s1.regs := by unfold BttNotReset at hbtt ⊢; rw [h10r]; exact hbtt
  have hs2 : s2 = s1 := resetCheck_esb hbtt1 hRst
  rw [hs2] at hPre
  have hed1 : EdesrZero s1.regs := by unfold EdesrZero at hedesr ⊢; rw [h10r]; exact hedesr
  have e3 : s3.regs = { s1.regs with bank_BitVec_32 := (s1.regs.bank_BitVec_32.set ._EDSCR
      (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s1.regs) 1#1)) } ∧
      s3.mem = s1.mem ∧ s3.tags = s1.tags ∧ s3.events = s1.events := by
    unfold userPrefix at hPre
    obtain ⟨_, u1, h1, hPre⟩ := bind_ok_elim hPre
    obtain ⟨_, u2, h2, hPre⟩ := bind_ok_elim hPre
    obtain ⟨w0, u3, h3, hPre⟩ := bind_ok_elim hPre
    obtain ⟨_, u4, h4, hPre⟩ := bind_ok_elim hPre
    obtain ⟨w1, u5, h5, hPre⟩ := bind_ok_elim hPre
    have r1 : u1.regs = s1.regs ∧ u1.mem = s1.mem ∧ u1.tags = s1.tags ∧ u1.events = s1.events := by
      have := (EStateM.Result.ok.inj h1).2; rw [← this]; exact ⟨rfl, rfl, rfl, rfl⟩
    have r2 : u2.regs = u1.regs ∧ u2.mem = u1.mem ∧ u2.tags = u1.tags ∧ u2.events = u1.events := by
      have := (EStateM.Result.ok.inj h2).2; rw [← this]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [IsaWitness.Std.Exception.edscr_read_run] at h3
    obtain ⟨hw0, hu3⟩ := EStateM.Result.ok.inj h3
    unfold EDSCR_write at h4
    have hu4 := (EStateM.Result.ok.inj h4).2
    obtain ⟨hw1, hu5⟩ := readReg_eq h5
    have h4r : u4.regs = { s1.regs with bank_BitVec_32 := (s1.regs.bank_BitVec_32.set ._EDSCR
        (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s1.regs) 1#1)) } := by
      rw [← hu4, ← hw0, ← hu3]
      dsimp only
      rw [r2.1, r1.1, mdccsr_pipe_noop]
      have hmd : Register.MDCCSR_EL0.set (Register.MDCCSR_EL0.get s1.regs) s1.regs = s1.regs := by
        simp only [Register.MDCCSR_EL0, Regs.ref_BitVec_64]
        cases s1.regs; congr 1; funext x; simp [RegMap.set]; rintro rfl; rfl
      rw [hmd]; rfl
    have hed : w1 = 0#32 := by
      rw [hw1, h4r]
      change (s1.regs.bank_BitVec_32.set ._EDSCR
        (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s1.regs) 1#1)) .EDESR = 0#32
      simp only [RegMap.set]; exact hed1 --
    rw [hu5, hed] at hPre
    have h0 : (!IsZero (0#32 : BitVec 32)) = false := by decide
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hPre
    have hs3 : u4 = s3 := (EStateM.Result.ok.inj hPre).2
    rw [← hs3]
    refine ⟨h4r, ?_, ?_, ?_⟩
    · have h4m : u4.mem = u2.mem := by rw [← hu4, ← hu3]
      exact h4m.trans (r2.2.1.trans r1.2.1)
    · have h4t : u4.tags = u2.tags := by rw [← hu4, ← hu3]
      exact h4t.trans (r2.2.2.1.trans r1.2.2.1)
    · have h4e : u4.events = u2.events := by rw [← hu4, ← hu3]
      exact h4e.trans (r2.2.2.2.trans r1.2.2.2)
  have h3a64 : s3.regs.PSTATE.nRW = 0#1 := by rw [e3.1]; exact h10r ▸ hUser.aarch64
  unfold userFetchAddr at hAddr
  obtain ⟨w4, u1, h1, hAddr⟩ := bind_ok_elim hAddr
  have hw4 : w4 = false ∧ u1 = s3 := by
    obtain ⟨p, ua, ha, h1⟩ := bind_ok_elim h1
    obtain ⟨hp, hua⟩ := readReg_eq ha
    rw [hua, hp] at h1
    have hnrw : (Register.PSTATE.get s3.regs).nRW = 0#1 := h3a64
    simp only [hnrw, show (0#1 == (1#1 : BitVec 1)) = false from rfl] at h1
    exact ⟨(EStateM.Result.ok.inj h1).1.symm, (EStateM.Result.ok.inj h1).2.symm⟩
  rw [hw4.1, hw4.2] at hAddr
  obtain ⟨_, u2, h2, hAddr⟩ := bind_ok_elim hAddr
  obtain ⟨_, u3, h3, hAddr⟩ := bind_ok_elim hAddr
  have hu2 : u2 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false } } :=
    (EStateM.Result.ok.inj h2).2.symm
  have hu3 : u3 = { u2 with regs := { u2.regs with ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj h3).2.symm
  rw [thisInstrAddr_run] at hAddr
  have hs4 : u3 = s4 := (EStateM.Result.ok.inj hAddr).2
  rw [← hs4, hu3, hu2]
  refine ⟨?_, e3.2.1.trans h10m, e3.2.2.1.trans h10t, e3.2.2.2.trans h10e⟩
  change { { s3.regs with ShouldAdvanceIT := false } with ShouldAdvanceSS := true } = s4Regs s.regs
  rw [e3.1, h10r]; rfl

theorem reachExec_dczid_eq_pf
    {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hUser : Debug.UserCtx s) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hEd0 : EdesrZero s.regs) (hBtt : BttNotReset s.regs)
    (hReach : ReachExec s sF sX drawn w) :
    Register.DCZID_EL0.get sX.regs = Register.DCZID_EL0.get s.regs := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  have hr4 := (reachFetch_s4_rel_pf hUser hNoTme hEd0 hBtt hRF).1
  have eAll : esbProj2 sX = esbProj2 s4 := (userMid_a64_esb hMid).trans (fetchInstr_a64_esb hFetch)
  have h4 : Register.DCZID_EL0.get s4.regs = Register.DCZID_EL0.get s.regs := by
    rw [hr4]; rfl
  exact (congrArg (fun p => p.2.2.2.2.2) eAll).trans h4

end IsaWitness.ModelIface.Arch.S3ReachEsb
