/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Arch.Interface.S3PacWpDet
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacAddressQueries
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Arch.S3PacWpDet

namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]


-- `Strip` keeps registers, memory and tags on every successful return (generated from the model
-- source).
source_success_projection_frame strip_regsMemTags :
  (fun (addr : BitVec 64) (data : Bool) => Strip addr data) using
    (fun (s : SequentialState Regs oracleChoiceSource) => (s.regs, s.mem, s.tags))

/-! ## Returning runs that keep registers -/

def RetP {α : Type} (m : SailM α) (s : IsaWitness.Std.State) (P : α → Prop) : Prop :=
  ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ P v

theorem retP_bind {α β : Type} {m : SailM α} {f : α → SailM β} {s : IsaWitness.Std.State}
    {P : α → Prop} {Q : β → Prop}
    (h : RetP m s P) (k : ∀ v t, P v → t.regs = s.regs → RetP (f v) t Q) : RetP (m >>= f) s Q := by
  obtain ⟨v, t, hr, ht, hp⟩ := h
  obtain ⟨w, u, hr', hu, hq⟩ := k v t hp ht
  exact ⟨w, u, by simp only [bind, EStateM.bind, hr]; exact hr', hu.trans ht, hq⟩

theorem retP_pure {α : Type} (v : α) (s : IsaWitness.Std.State) {P : α → Prop} (h : P v) :
    RetP (pure v : SailM α) s P := ⟨v, s, rfl, rfl, h⟩

theorem retP_assert {β : Type} {c : Bool} (msg : String) {f : Unit → SailM β} {s :
  IsaWitness.Std.State}
    {Q : β → Prop} (hc : c = true) (k : RetP (f ()) s Q) : RetP (ArmFull.assert c msg >>= f) s Q :=
      by
  subst hc
  obtain ⟨w, u, h, hu, hq⟩ := k
  exact ⟨w, u, by rw [← h]; rfl, hu, hq⟩

theorem retP_pstate (s : IsaWitness.Std.State) :
    RetP (readReg Register.PSTATE) s (fun p => p = s.regs.PSTATE) := ⟨_, s, rfl, rfl, rfl⟩

theorem retP_draw (n w : Nat) (s : IsaWitness.Std.State) :
    RetP (do let l ← PreSail.occLabel n; undefined_bitvector_at l w) s (fun _ => True) := by
  obtain ⟨v, t, hr, h1, -, -, -⟩ := Exception.Drive.keeps_occ_draw n (fun l =>
    undefined_bitvector_at l w)
    (fun _ _ => ⟨_, rfl⟩) s
  exact ⟨v, t, hr, h1, trivial⟩

/-! ## The TxSZ window -/

def minTx (r : Regs) (tgx : TGx) (ds : BitVec 1) : Int :=
  if (featureAt r .FEAT_LVA && (tgx == .TGx_64KB)) || (ds == 1#1) then 12 else 16

def maxTx (r : Regs) (tgx : TGx) : Int :=
  if featureAt r .FEAT_TTST then
    match tgx with | .TGx_4KB => 48 | .TGx_16KB => 48 | .TGx_64KB => 47
  else 39

theorem minTx_run (regime : Regime) (tgx : TGx) (ds : BitVec 1) (s : IsaWitness.Std.State) :
    AArch64_S1MinTxSZ regime 0#1 ds tgx s = .ok (minTx s.regs tgx ds) s := by
  simp only [AArch64_S1MinTxSZ, Have56BitVAExt, Have52BitVAExt, feature_run,
    Bind.bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte,
    BitVec.reduceBEq, Bool.and_false, minTx]

theorem maxTx_run (tgx : TGx) (s : IsaWitness.Std.State) :
    AArch64_MaxTxSZ tgx s = .ok (maxTx s.regs tgx) s := by
  simp only [AArch64_MaxTxSZ, HaveSmallTranslationTableExt, feature_run, Bind.bind, EStateM.bind,
    pure, EStateM.pure, maxTx]
  rfl

theorem minTx_ge (r : Regs) (tgx : TGx) (ds : BitVec 1) : 12 ≤ minTx r tgx ds := by
  unfold minTx; split <;> decide

theorem maxTx_le (r : Regs) (tgx : TGx) : maxTx r tgx ≤ 48 := by
  unfold maxTx; split <;> cases tgx <;> decide

/-- Inside the model's window the effective TxSZ is the raw field (no fault, no clamp). -/
theorem pacEffectiveTxSZ_window (regime : Regime) (wp : S1TTWParams) (s : IsaWitness.Std.State)
    (hd : wp.d128 = 0#1) (lo : minTx s.regs wp.tgx wp.ds ≤ (wp.txsz.toNat : Int))
    (hi : (wp.txsz.toNat : Int) ≤ maxTx s.regs wp.tgx) :
    AArch64_PACEffectiveTxSZ regime wp s = .ok wp.txsz s := by
  have low : ((BitVec.toNat wp.txsz) <b minTx s.regs wp.tgx wp.ds) = false := by
    change decide ((wp.txsz.toNat : Int) < _) = false
    exact decide_eq_false (by omega)
  have high : ((BitVec.toNat wp.txsz) >b maxTx s.regs wp.tgx) = false := by
    change decide (maxTx s.regs wp.tgx < (wp.txsz.toNat : Int)) = false
    exact decide_eq_false (by omega)
  have minAt : AArch64_S1MinTxSZ regime wp.d128 wp.ds wp.tgx s = .ok (minTx s.regs wp.tgx wp.ds) s
    := by
    rw [hd]; exact minTx_run regime wp.tgx wp.ds s
  have maxAt := maxTx_run wp.tgx s
  have noFault : AArch64_S1TxSZFaults regime wp s = .ok false s := by
    simp only [AArch64_S1TxSZFaults, IsaWitness.Std.Regime.bind_okS minAt,
      IsaWitness.Std.Regime.bind_okS maxAt, low, high,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  simp only [AArch64_PACEffectiveTxSZ, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.lift, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, bind, EStateM.bind, EStateM.map,
    liftM, monadLift, MonadLift.monadLift, Functor.map,
    minAt, maxAt, noFault, low, high, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]

/-! ## `CalculateBottomPACBit` -/

theorem security0_nonSecure {r : Regs} (h : NonSecureCycle r) : IsaWitness.Std.Mem.security0 r
  = .SS_NonSecure := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold IsaWitness.Std.Mem.security0
  simp [h1, h2]
  exact h3

/-- At an EL0 non-secure state whose `cfgAt` is defined at the selected half, the bottom PAC bit is
  `64 - TxSZ` with
TxSZ inside the model window, so it lies in `[16, 52]`. -/
theorem bottomPACBit_window (top : BitVec 1) (s0 s : IsaWitness.Std.State) (hs : s.regs = s0.regs)
    (el0 : s0.regs.PSTATE.EL = EL0) (no32 : IsaWitness.Std.Regime.noAArch32Above s0.regs) (enc :
      SecurityEncodingValid s0.regs)
    (ns : NonSecureCycle s0.regs) (hcfg : (cfgAt s0 (BitVec.replicateBits top 64)).isSome) :
    RetP (CalculateBottomPACBit top) s (fun b => 16 ≤ b ∧ b ≤ 52) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hcfg
  obtain ⟨wp0, hf⟩ := cfgAt_facts hc
  have hReg : EvalTo (TranslationRegime EL0) s0 c.regime := EvalTo.ofDetH (hWpDet.regime0_det s0)
    hf.regime rfl
  have hWp := hWpDet.wp_det hf (s0 := s0) rfl
  obtain ⟨mn, mx, hmn, hmx, hlo, hhi⟩ := hf.txsz
  have hz := hf.zero
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨hd128, hds⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hz
  rw [hd128] at hmn
  unfold runVal at hmn hmx
  rw [minTx_run] at hmn
  rw [maxTx_run] at hmx
  simp only [Option.some.injEq] at hmn hmx
  subst hmn hmx
  unfold CalculateBottomPACBit
  refine retP_bind (retP_pstate s) fun p t hp ht => ?_
  subst hp
  have ht0 : t.regs = s0.regs := ht.trans hs
  rw [hs, el0]
  obtain ⟨u, hu, hFu⟩ := hReg t ht0
  refine retP_bind (P := fun r => r = c.regime) ⟨c.regime, u, hu, hFu.1, rfl⟩ fun r u' hr hu' => ?_
  subst hr
  have hu's : u'.regs = s0.regs := hu'.trans ht0
  have hsec : CurrentSecurityState () u' =
      .ok (IsaWitness.Std.Mem.security0 u'.regs) (skipState (IsaWitness.Std.Mem.security0Sites
        u'.regs) u') := by
    unfold CurrentSecurityState
    exact IsaWitness.Std.Mem.securityStateAtEL_run' _ (hu's ▸ el0) u' (hu's ▸ no32) (hu's ▸ enc)
  rw [hu's, security0_nonSecure ns] at hsec
  refine retP_bind (P := fun x => x = SecurityState.SS_NonSecure) ⟨_, _, hsec, skipState_regs _ _,
    rfl⟩ fun ss v hss hv => ?_
  subst hss
  have hvs : v.regs = s0.regs := hv.trans hu's
  obtain ⟨w, t', hw, hFw, hproj⟩ := hWp v hvs
  refine retP_bind (P := fun w => wpProj w = wpProj wp0) ⟨w, t', hw, hFw.1, hproj⟩ fun w' t'' hp'
    ht'' => ?_
  simp only [Prod.mk.injEq] at hp'
  obtain ⟨htgx, htx, -, -, -, -, -, -, -, -, -, -, hd, hds', -, -, -, -, -⟩ := hp'
  have hts : t''.regs = s0.regs := ht''.trans hvs
  have hEff : AArch64_PACEffectiveTxSZ c.regime w' t'' = .ok w'.txsz t'' := by
    refine pacEffectiveTxSZ_window c.regime w' t'' (hd.trans hd128) ?_ ?_
    · rw [hts, htgx, hds', htx]; exact hlo
    · rw [hts, htgx, htx]; exact hhi
  refine retP_bind (P := fun x => x = w'.txsz) ⟨_, _, hEff, rfl, rfl⟩ fun x t3 hx _ => ?_
  subst hx
  refine retP_pure _ _ ?_
  have a := minTx_ge s0.regs wp0.tgx wp0.ds
  have b := maxTx_le s0.regs wp0.tgx
  rw [htx]
  try dsimp only
  constructor <;> omega

/-! ## `EffectiveMTX` at EL0 -/

theorem retP_bindT {α β : Type} {m : SailM α} {f : α → SailM β} {s : IsaWitness.Std.State}
    {Q : β → Prop} (h : RetP m s (fun _ => True)) (k : ∀ v t, t.regs = s.regs → RetP (f v) t Q) :
    RetP (m >>= f) s Q :=
  retP_bind h fun v t _ ht => k v t ht

theorem effectiveMTX_el0 (address : BitVec 64) (isInstr : Bool) (s : IsaWitness.Std.State)
    (no32 : IsaWitness.Std.Regime.noAArch32Above s.regs) :
    RetP (EffectiveMTX address isInstr EL0) s (fun _ => True) := by
  unfold EffectiveMTX
  refine retP_bindT (retP_draw 741 1 s) fun _ s1 h1 => ?_
  refine retP_bind (P := fun b => b = true)
    ⟨_, _, IsaWitness.Std.Regime.haveEL_run EL0 s1, rfl, rfl⟩ fun _ s2 hb h2 => ?_
  refine retP_assert _ hb ?_
  have h2s : s2.regs = s.regs := h2.trans h1
  refine retP_bind (P := fun r => r ≠ EL0)
    ⟨_, _, IsaWitness.Std.Regime.s1Regime0_run s2, IsaWitness.Std.Regime.s1Regime0_regs s2,
      IsaWitness.Std.Regime.s1Regime0_ne s2⟩ fun r s3 hr h3 => ?_
  have h3s : s3.regs = s.regs := h3.trans h2s
  refine retP_bind (P := fun b => b = false)
    ⟨_, _, IsaWitness.Std.Regime.elUsing_run r s3 hr, IsaWitness.Std.Regime.elUsing_regs r s3,
      IsaWitness.Std.Regime.elUsing_false r s3 (h3s ▸ no32) hr⟩ fun _ s4 hw _ => ?_
  refine retP_assert _ (by rw [hw]; rfl) ?_
  refine retP_bindT (retP_bindT ⟨_, _, rfl, rfl, trivial⟩ fun _ _ _ => retP_pure _ _ trivial) fun _
    s5 _ => ?_
  have vhe : ∀ t : IsaWitness.Std.State, HaveVirtHostExt () t = .ok (featureAt t.regs .FEAT_VHE) t
    := fun t => by
    simp only [HaveVirtHostExt, feature_run]
  split
  · exact retP_pure _ _ trivial
  · repeat' (first
      | exact retP_pure _ _ trivial
      | exact ⟨_, _, IsaWitness.Std.Regime.elIsInHost0_run _,
          IsaWitness.Std.Regime.elIsInHost0_regs _, trivial⟩
      | refine retP_bindT ⟨_, _, IsaWitness.Std.Regime.elIsInHost0_run _,
          IsaWitness.Std.Regime.elIsInHost0_regs _, trivial⟩ fun _ _ _ => ?_
      | refine retP_bindT ⟨_, _, vhe _, rfl, trivial⟩ fun _ _ _ => ?_
      | refine retP_bindT ⟨_, _, rfl, rfl, trivial⟩ fun _ _ _ => ?_
      | dsimp only
      | refine retP_bindT (retP_bindT ⟨_, _, vhe _, rfl, trivial⟩ fun _ _ _ => ?_) fun _ _ _ => ?_
      | split)

/-! ## `Strip` -/

/-- The translation half `Strip` consults: bit 55 of the pointer (as the model computes it). -/
def stripHalf (addr : BitVec 64) : BitVec 1 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access addr
  55])


/-- `Strip` returns at an EL0 non-secure call state whose `cfgAt` is defined at both halves. -/
theorem strip_returns (addr : BitVec 64) (data : Bool) (s : IsaWitness.Std.State)
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : IsaWitness.Std.Regime.noAArch32Above s.regs) (enc :
      SecurityEncodingValid s.regs)
    (ns : NonSecureCycle s.regs) (hcfg : (cfgAt s (BitVec.replicateBits (stripHalf addr)
      64)).isSome) :
    ∃ v t, Strip addr data s = .ok v t := by
  suffices h : RetP (Strip addr data) s (fun _ => True) by
    obtain ⟨v, t, h, -⟩ := h; exact ⟨v, t, h⟩
  unfold Strip
  refine retP_bind (retP_draw 1292 64 s) fun _ s1 _ h1 => ?_
  refine retP_bind (retP_pstate s1) fun p s2 hp h2 => ?_
  subst hp
  rw [h1, el0]
  refine retP_bind (P := fun _ => True) (⟨_, _, Regime.effTbi0_run addr (!data) s2
    (Regime.effTbiOk_of s2 (h2.trans h1 ▸ no32)),
    Regime.effTbi0_regs addr (!data) s2, trivial⟩) fun _ s3 _ h3 => ?_
  try dsimp only
  refine retP_bind (retP_pstate s3) fun p' s4 hp' h4 => ?_
  subst hp'
  have h3s : s3.regs = s.regs := h3.trans (h2.trans h1)
  rw [h3s, el0]
  refine retP_bind (effectiveMTX_el0 addr (!data) s4 (h4.trans h3s ▸ no32)) fun _ s5 _ h5 => ?_
  try dsimp only
  have h5s : s5.regs = s.regs := h5.trans (h4.trans h3s)
  refine retP_bind (bottomPACBit_window _ s s5 h5s el0 no32 enc ns hcfg) fun b s6 hb _ => ?_
  obtain ⟨hb1, hb2⟩ := hb
  try dsimp only
  split
  · exact retP_pure _ _ trivial
  · split
    · refine retP_assert _ (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
      refine retP_assert _ (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
      exact retP_pure _ _ trivial
    · split
      · refine retP_assert _ (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
        refine retP_assert _ (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
        exact retP_pure _ _ trivial
      · refine retP_assert _ (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
        refine retP_assert _ (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
        exact retP_pure _ _ trivial

/-! ## The call -/

/-- The configuration premise `Strip ptr` uses: `cfgAt` is defined at the translation half that bit
  55 of `ptr`
selects (under `DataMemoryBacked sX` it is `hB.cfg _`). -/
def StripCfgAt (sX : IsaWitness.Std.State) (ptr : BitVec 64) : Prop :=
  (cfgAt sX (BitVec.replicateBits (stripHalf ptr) 64)).isSome

/-- **`XPACI`/`XPACD`/`XPACLRI` at an EL0 call state.** `Strip` returns and writes nothing, so the
  call keeps
`ExecInvW` (strong shape, any untaken/taken predicates). -/
theorem pacStrip_runOK2 {W : Footprint} {sX u : IsaWitness.Std.State} {ptr : BitVec 64} (hC :
  StripCfgAt sX ptr)
    (hI : ExecInvW W sX u) (data : Bool) {Iw E : IsaWitness.Std.State → Prop} :
    StepOK (ExecInvW W sX) Iw E ((Call.pac (.strip ptr data)).run u) := by
  have hW : ExecW sX u := hI.1.1
  have ready := hW.1
  have user := ready.1.user
  have hcfg : (cfgAt u (BitVec.replicateBits (stripHalf ptr) 64)).isSome := by
    rw [hW.2.2.2.2.1]; exact hC
  obtain ⟨v, t, hrun⟩ := strip_returns ptr data u user.el0 user.noAArch32Above user.securityEncoding
    ready.2 hcfg
  have hf := strip_regsMemTags ptr data u v t hrun
  change StepOK _ _ _ (Strip ptr data u)
  rw [hrun]
  exact sI_same u t (congrArg Prod.fst hf) (congrArg (fun x => x.2.1) hf) (congrArg (fun x => x.2.2)
    hf) hI


end IsaWitness.ModelIface.Step.S3Pac
