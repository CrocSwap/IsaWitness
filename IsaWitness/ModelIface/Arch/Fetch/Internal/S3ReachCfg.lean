/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3ReachCfg
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachCfgA
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachCfgMem

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core

namespace IsaWitness.ModelIface.Arch.S3ReachCfg
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 200000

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

private theorem cfgProj_of_regs {s t : State} (h : t.regs = s.regs) : cfgProj t = cfgProj s := by
  unfold cfgProj; rw [h]

private theorem cfgProj2_of_regs {s t : State} (h : t.regs = s.regs) :
    cfgProj2 t = cfgProj2 s := by
  unfold cfgProj2; rw [h]

private theorem cycleDraws_cfg {s s0 : State} {req : InterruptReq}
    (h : cycleDraws s = .ok req s0) : cfgProj s0 = cfgProj s := by
  unfold cycleDraws at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have hu3 : u3 = s0 := (EStateM.Result.ok.inj h).2
  have e1 : cfgProj u1 = cfgProj s := cfgProj_of_regs (undef_bool_regs h1)
  have e2 : cfgProj u2 = cfgProj u1 := ok_preserves (halted_cfg ()) h2
  have e3 : cfgProj u3 = cfgProj u2 := cfgProj_of_regs (undef_irq_regs h3)
  rw [← hu3]
  exact e3.trans (e2.trans e1)

private theorem resetCheck_cfg {s1 s2 : State} (hbtt : BttNotReset s1.regs)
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

private theorem userPrefix_cfg {s2 s3 : State} {drawn : __InstrEnc × BitVec 32}
    (hedesr : EdesrZero s2.regs) (h : userPrefix s2 = .ok drawn s3) :
    cfgProj s3 = cfgProj s2 := by
  unfold userPrefix at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  obtain ⟨_, u4, h4, h⟩ := bind_ok_elim h
  obtain ⟨w1, u5, h5, h⟩ := bind_ok_elim h
  have e1 : cfgProj u1 = cfgProj s2 := cfgProj_of_regs (undef_enc_regs h1)
  have e2 : cfgProj u2 = cfgProj u1 := cfgProj_of_regs (undef_bv_regs h2)
  have e3 : cfgProj u3 = cfgProj u2 := cfgProj_of_regs (edscr_read_regs h3)
  have e4 : cfgProj u4 = cfgProj u3 := ok_preserves (edscrWrite_cfg _) h4
  obtain ⟨hw1, hu5⟩ := readReg_eq h5
  have e40 : cfgProj u4 = cfgProj s2 := e4.trans (e3.trans (e2.trans e1))
  have hed4 : Register.EDESR.get u4.regs = 0#32 := by
    have h0 : (cfgProj u4).2.2.1 = (cfgProj s2).2.2.1 := congrArg (fun p => p.2.2.1) e40
    exact h0.trans hedesr
  rw [hu5, hw1, hed4] at h
  have hz : (!IsZero (0#32 : BitVec 32)) = false := by decide
  dsimp only at h
  rw [hz] at h
  have hu7 : u4 = s3 := (EStateM.Result.ok.inj h).2
  rw [← hu7]
  exact e40

private theorem userFetchAddr_cfg {s3 s4 : State} {pc : BitVec 64}
    (h : userFetchAddr s3 = .ok pc s4) : cfgProj s4 = cfgProj s3 := by
  unfold userFetchAddr at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have e1 : cfgProj u1 = cfgProj s3 := by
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
  have e2 : cfgProj u2 = cfgProj u1 := by
    have := (EStateM.Result.ok.inj h2).2; rw [← this]; rfl
  have e3 : cfgProj u3 = cfgProj u2 := by
    have := (EStateM.Result.ok.inj h3).2; rw [← this]; rfl
  have e4 : cfgProj s4 = cfgProj u3 := ok_preserves (thisInstrAddr_cfg ()) h
  exact e4.trans (e3.trans (e2.trans e1))

private theorem setBTypeCompat_cfg2 {b : Bool} {s u : State} {v : Unit}
    (h : SetBTypeCompatible b s = .ok v u) : cfgProj2 u = cfgProj2 s := by
  unfold SetBTypeCompatible at h
  have := (EStateM.Result.ok.inj h).2; rw [← this]; rfl

private theorem pcRead_regs {s u : State} {v : BitVec 64}
    (h : PC_read () s = .ok v u) : u.regs = s.regs := by
  unfold PC_read at h
  have := (EStateM.Result.ok.inj h).2; rw [← this]

private theorem fetchInstr_a64_cfg {pc : BitVec 64} {s4 sF : State} {w : BitVec 32}
    (h : (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) :
    cfgProj2 sF = cfgProj2 s4 := by
  unfold __FetchInstr at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  have e1 : cfgProj2 u1 = cfgProj2 s4 := cfgProj2_of_regs (undef_bv_regs h1)
  clear h1
  obtain ⟨_, u2, h2, h⟩ := bind_ok_elim h
  have e2 : cfgProj2 u2 = cfgProj2 u1 := cfgProj2_of_regs (undef_bv_regs h2)
  clear h2
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have e3 : cfgProj2 u3 = cfgProj2 u2 := cfgProj2_of_regs (undef_bool_regs h3)
  clear h3
  obtain ⟨_, u4, h4, h⟩ := bind_ok_elim h
  have e4 : cfgProj2 u4 = cfgProj2 u3 := cfgProj2_of_regs (undef_enc_regs h4)
  clear h4
  obtain ⟨_, u5, h5, h⟩ := bind_ok_elim h
  have e5 : cfgProj2 u5 = cfgProj2 u4 := cfgProj2_of_regs (undef_bv_regs h5)
  clear h5
  obtain ⟨acc, u6, h6, h⟩ := bind_ok_elim h
  have e6 : cfgProj2 u6 = cfgProj2 u5 := ok_preserves (createAcc_cfg ()) h6
  clear h6
  obtain ⟨_, u7, h7, h⟩ := bind_ok_elim h
  have e7 : cfgProj2 u7 = cfgProj2 u6 := setBTypeCompat_cfg2 h7
  clear h7
  obtain ⟨_, u8, h8, h⟩ := bind_ok_elim h
  have e8 : cfgProj2 u8 = cfgProj2 u7 := ok_preserves (checkSS_cfg ()) h8
  clear h8
  obtain ⟨ps, u9, h9, h⟩ := bind_ok_elim h
  have e9 : cfgProj2 u9 = cfgProj2 u8 := by rw [(readReg_eq h9).2]
  clear h9
  have ePre : cfgProj2 u9 = cfgProj2 s4 :=
    e9.trans (e8.trans (e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1)))))))
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9
  by_cases hnrw : (ps.nRW == 0#1) = true
  · simp only [hnrw] at h
    obtain ⟨_, u10, h10, h⟩ := bind_ok_elim h
    have e10 : cfgProj2 u10 = cfgProj2 u9 := ok_preserves (checkPC_cfg ()) h10
    clear h10
    obtain ⟨pc1, u11, h11, h⟩ := bind_ok_elim h
    have e11 : cfgProj2 u11 = cfgProj2 u10 := cfgProj2_of_regs (pcRead_regs h11)
    clear h11
    obtain ⟨_, u12, h12, h⟩ := bind_ok_elim h
    have e12 : cfgProj2 u12 = cfgProj2 u11 := ok_preserves (memSingleRead_cfg pc1 4 acc true) h12
    clear h12
    obtain ⟨_, u13, h13, h⟩ := bind_ok_elim h
    have e13 : cfgProj2 u13 = cfgProj2 u12 := ok_preserves (checkIll_cfg ()) h13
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

private theorem userMid_a64_cfg {w : BitVec 32} {sF sX : State}
    (h : userMid .__A64 w sF = .ok () sX) : cfgProj2 sX = cfgProj2 sF := by
  unfold userMid at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok_elim h
  have e1 : cfgProj2 u1 = cfgProj2 sF := by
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
  have e2 : cfgProj2 u2 = cfgProj2 u1 := ok_preserves (pmu_cfg _) h2
  clear h2
  obtain ⟨_, u3, h3, h⟩ := bind_ok_elim h
  have e3 : cfgProj2 u3 = cfgProj2 u2 := by
    have := (EStateM.Result.ok.inj h3).2; rw [← this]; rfl
  clear h3
  obtain ⟨_, u4, h4, h⟩ := bind_ok_elim h
  have e4 : cfgProj2 u4 = cfgProj2 u3 := by
    have := (EStateM.Result.ok.inj h4).2; rw [← this]; rfl
  clear h4
  obtain ⟨_, u5, h5, h⟩ := bind_ok_elim h
  have e5 : cfgProj2 u5 = cfgProj2 u4 := by
    unfold __DefaultCond at h5
    obtain ⟨_, ua, ha', h5'⟩ := bind_ok_elim h5
    have hregs := undef_bv_regs ha'
    have hu5 := (EStateM.Result.ok.inj h5').2
    rw [← hu5]; exact cfgProj2_of_regs hregs
  clear h5
  obtain ⟨_, u6, h6, h⟩ := bind_ok_elim h
  have e6 : cfgProj2 u6 = cfgProj2 u5 := by
    unfold __SetThisInstrDetails at h6
    obtain ⟨_, ua, ha', h6'⟩ := bind_ok_elim h6
    obtain ⟨_, ub, hb', h6''⟩ := bind_ok_elim h6'
    have ea : cfgProj2 ua = cfgProj2 u5 := by
      rw [← (EStateM.Result.ok.inj ha').2]; rfl
    have eb : cfgProj2 ub = cfgProj2 ua := by
      rw [← (EStateM.Result.ok.inj hb').2]; rfl
    have ec : cfgProj2 u6 = cfgProj2 ub := by
      rw [← (EStateM.Result.ok.inj h6'').2]; rfl
    exact ec.trans (eb.trans ea)
  clear h6
  have e7 : cfgProj2 sX = cfgProj2 u6 := ok_preserves (spePre_cfg ()) h
  exact e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1)))))

theorem reachExec_mdscr_pmu_pf {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hedesr : EdesrZero s.regs) (hbtt : BttNotReset s.regs)
    (hReach : ReachExec s sF sX drawn w) :
    sX.regs.bank_BitVec_64 .MDSCR_EL1 = s.regs.bank_BitVec_64 .MDSCR_EL1 ∧
    sX.regs.bank_BitVec_64 .PMUSERENR_EL0 = s.regs.bank_BitVec_64 .PMUSERENR_EL0 := by
  obtain ⟨s4, ⟨req, s0, s1, s2, s3, hD, hTpi, hRst, hPre, hAddr⟩, hFetch, hMid⟩ := hReach
  have e0 : cfgProj s0 = cfgProj s := cycleDraws_cfg hD
  have e1 : cfgProj s1 = cfgProj s0 := ok_preserves (tpi_cfg req) hTpi
  have hbtt1 : BttNotReset s1.regs := by
    have h0 : s1.regs.Branchtypetaken = s.regs.Branchtypetaken :=
      congrArg (fun p => p.2.2.2) (e1.trans e0)
    unfold BttNotReset at hbtt ⊢
    rw [h0]; exact hbtt
  have hs2 : s2 = s1 := resetCheck_cfg hbtt1 hRst
  rw [hs2] at hPre
  have hed1 : EdesrZero s1.regs := by
    have h0 : (cfgProj s1).2.2.1 = (cfgProj s).2.2.1 :=
      congrArg (fun p => p.2.2.1) (e1.trans e0)
    unfold EdesrZero at hedesr ⊢
    change s1.regs.bank_BitVec_32 .EDESR = 0#32
    exact h0.trans hedesr
  have e3 : cfgProj s3 = cfgProj s1 := userPrefix_cfg hed1 hPre
  have e4 : cfgProj s4 = cfgProj s3 := userFetchAddr_cfg hAddr
  have e40 : cfgProj s4 = cfgProj s := e4.trans (e3.trans (e1.trans e0))
  have e42 : cfgProj2 s4 = cfgProj2 s :=
    Prod.ext (congrArg (fun p => p.1) e40) (congrArg (fun p => p.2.1) e40)
  have eF : cfgProj2 sF = cfgProj2 s4 := fetchInstr_a64_cfg hFetch
  have eX : cfgProj2 sX = cfgProj2 sF := userMid_a64_cfg hMid
  have eAll : cfgProj2 sX = cfgProj2 s := eX.trans (eF.trans e42)
  exact ⟨congrArg Prod.fst eAll, congrArg Prod.snd eAll⟩

end IsaWitness.ModelIface.Arch.S3ReachCfg
