module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Frames
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.SL
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof

open IsaWitness.Std.Translate

set_option autoImplicit false

-- CORE: model integer division on nonnegative operands is Nat division.
private theorem floorDivNat (n d : Nat) : fdiv_int (n : Int) (d : Int) = ((n / d : Nat) : Int) := by
  unfold fdiv_int
  have hn : ¬ (n : Int) < 0 := by omega
  have hd : ¬ (d : Int) < 0 := by omega
  simp [hn, hd]

private theorem shiftOneNat (n : Nat) : _shl_int_general 1 (n : Int) = ((2 ^ n : Nat) : Int) := by
  unfold _shl_int_general
  simp only [Int.natCast_nonneg, decide_true, ↓reduceIte, Int.toNatChecked, Int.toNat_natCast]
  change Sail.Nat.iterate (fun a : Int => a * 2) n 1 = _
  have times (k : Nat) (a : Int) : Sail.Nat.iterate (fun v : Int => v * 2) k a = a * (2 ^ k : Nat)
      := by
    induction k generalizing a with
    | zero => simp [Sail.Nat.iterate]
    | succ k ih =>
      rw [Sail.Nat.iterate, ih, Nat.pow_succ, Int.natCast_mul]
      simp [Int.mul_assoc, Int.mul_comm]
  simp [times]

private theorem alignNat (x : BitVec 56) (n : Nat) :
    (Align_bits x (_shl_int_general 1 (n : Int))).toNat = (x.toNat >>> n) <<< n := by
  have hle := Nat.div_mul_le_self x.toNat (2 ^ n)
  have hb := Nat.lt_of_le_of_lt hle x.isLt
  have hb57 : x.toNat / 2 ^ n * 2 ^ n < 2 ^ 57 := by omega
  rw [shiftOneNat]
  change (BitVec.extractLsb' 0 56
    (BitVec.ofInt 57 (fdiv_int (x.toNat : Int) (↑(2 ^ n : Nat)) * ↑(2 ^ n : Nat)))).toNat = _
  rw [floorDivNat, ← Int.natCast_mul, BitVec.ofInt_natCast]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb57, Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        Nat.pow_zero, Nat.div_one]

private theorem zeroUpdateNat (hi lo : Nat) (h : hi ≤ 55) (hl : lo ≤ hi)
    (x : BitVec (hi - lo + 1)) :
    (Sail.BitVec.updateSubrange (0#56) hi lo x).toNat = x.toNat <<< lo := by
  have hw : hi - lo + 1 ≤ 56 := by omega
  have hmul : x.toNat * 2 ^ lo < 2 ^ 56 := by
    calc x.toNat * 2 ^ lo < 2 ^ (hi - lo + 1) * 2 ^ lo :=
           Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos _)
      _ ≤ 2 ^ 56 := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.and_zero,
    BitVec.zero_or, BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth_of_le hw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul]

private theorem lowField (ttbr : BitVec 128) (hi lo : Nat) (h : hi < 64) :
    field ttbr.toNat hi lo = field (ttbr.setWidth 64).toNat hi lo := by
  apply field_congr_low (n := 64) _ _ _ h
  rw [BitVec.toNat_setWidth, Nat.mod_mod]

private theorem sliceField (ttbr : BitVec 128) (hi lo : Nat) (hl : lo ≤ hi) :
    (Sail.BitVec.extractLsb ttbr hi lo).toNat = field ttbr.toNat hi lo := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, field, Nat.shiftRight_eq_div_pow]
  congr 3
  omega

private theorem base48 (ttbr : BitVec 128) :
    (Sail.BitVec.updateSubrange (0#56) 47 1 (Sail.BitVec.extractLsb ttbr 47 1)).toNat =
      field (ttbr.setWidth 64).toNat 47 1 <<< 1 := by
  rw [zeroUpdateNat 47 1 (by decide) (by decide), sliceField _ _ _ (by decide),
    lowField _ _ _ (by decide)]

private theorem base52 (ttbr : BitVec 128) :
    (Sail.BitVec.updateSubrange (0#56) 51 6
      (Sail.BitVec.extractLsb ttbr 5 2 +++ Sail.BitVec.extractLsb ttbr 47 6)).toNat =
        (field (ttbr.setWidth 64).toNat 5 2 <<< 48) ||| (field (ttbr.setWidth 64).toNat 47 6 <<< 6)
            := by
  rw [zeroUpdateNat 51 6 (by decide) (by decide), BitVec.toNat_append,
    sliceField _ _ _ (by decide), sliceField _ _ _ (by decide),
    lowField ttbr 5 2 (by decide), lowField ttbr 47 6 (by decide),
    Nat.shiftLeft_or_distrib]
  simp only [Nat.shiftLeft_eq, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow, Nat.mul_assoc,
      Nat.reduceMul]

private theorem minTxSZ_noExtended (regime : Regime) (tg : TGx) :
    OkAll (AArch64_S1MinTxSZ regime 0#1 0#1 tg)
      (fun m => (if tg == .TGx_64KB then (12 : Int) else 16) ≤ m) := by
  unfold AArch64_S1MinTxSZ
  refine OkAll.bind' (Q := (· = false)) ?_ ?_
  · exact OkAll.bind fun b => OkAll.pure (by cases b <;> rfl)
  · intro b hb
    subst b
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine OkAll.bind' (Q := fun v =>
      (if tg == .TGx_64KB then (12 : Int) else 16) ≤ (if v = true then 12 else 16)) ?_ ?_
    · refine OkAll.bind fun feat => ?_
      cases tg <;> cases feat <;> exact OkAll.pure (by decide)
    · intro _ hvalue
      exact OkAll.pure hvalue

private theorem initParams {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (h : L4Hyp s s0 va c wp0 w) :
    w.tgx = c.tgx ∧ w.d128 = 0#1 ∧ w.ds = 0#1 ∧ w.txsz.toNat = c.txsz ∧ c.ps52 = (w.ps == 6#3) := by
  have hp := h.proj
  simp only [wpProj, Prod.mk.injEq] at hp
  have hz := h.facts.zero
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  refine ⟨hp.1.trans h.facts.tgx.symm, ?_, ?_,
    (congrArg BitVec.toNat hp.2.1).trans h.facts.txszEq.symm, ?_⟩
  · simp_all only
  · simp_all only
  · simpa only [hp.2.2.2.2.2.2.2.2.2.2.2.1] using h.facts.ps52

-- CORE: the model uses signed division and subtraction here, whereas the specification uses Nat.
private theorem initStartLevel {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (h : L4Hyp s s0 va c wp0 w) : AArch64_S1StartLevel w = (c.startLevel : Int) := by
  obtain ⟨htg, hd, _, htx, _⟩ := initParams h
  have hg := granule_lt_iaBits h.facts
  obtain ⟨mn, _, hmn, _, hmin, _⟩ := h.facts.txsz
  have zd : wp0.d128 = 0#1 := by
    have z := h.facts.zero
    simp_all only [Bool.and_eq_true, beq_iff_eq]
  have zs : wp0.ds = 0#1 := by
    have z := h.facts.zero
    simp_all only [Bool.and_eq_true, beq_iff_eq]
  rw [zd, zs, ← h.facts.tgx] at hmn
  have hmin' := (minTxSZ_noExtended c.regime c.tgx).runVal hmn
  rw [← h.facts.txszEq] at hmin
  let room := c.iaBits - 1 - granuleBits c.tgx
  have hroom : room / stride c.tgx ≤ 3 := by
    unfold room Cfg.iaBits
    cases ht : c.tgx <;> rw [ht] at hmin' <;> simp [granuleBits, stride]
    · change (16 : Int) ≤ mn at hmin'
      omega
    · change (16 : Int) ≤ mn at hmin'
      omega
    · change (12 : Int) ≤ mn at hmin'
      omega
  have hiasize := inputSize_model c w.txsz htx
  have hgmodel : TGxGranuleBits c.tgx = (granuleBits c.tgx : Int) := by cases c.tgx <;> rfl
  have hsmodel : TGxGranuleBits c.tgx - 3 = (stride c.tgx : Int) := by cases c.tgx <;> rfl
  have hs' : (granuleBits c.tgx : Int) - 3 = (stride c.tgx : Int) := by
    rw [← hgmodel]
    exact hsmodel
  have hroomInt : (c.iaBits : Int) - 1 - (granuleBits c.tgx : Int) = (room : Int) := by
    dsimp [room]
    omega
  unfold AArch64_S1StartLevel
  simp only [htg, hd, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, hiasize,
    hgmodel, hs', hroomInt, floorDivNat]
  change (3 : Int) - (room / stride c.tgx : Nat) = (c.startLevel : Int)
  exact (Int.ofNat_sub hroom).symm

private theorem pureFrame {α : Type} (v : α) : FrameOk (pure v : SailM α) :=
  fun s => ⟨v, s, rfl, Frame.refl s⟩

private theorem shareFrame (sh : BitVec 2) : FrameOk (DecodeShareability sh) := by
  unfold DecodeShareability
  split <;> try exact pureFrame _
  refine FrameOk.bind ?_ ?_
  · change FrameOk (C47PickShareability ())
    unfold C47PickShareability
    refine FrameOk.bind (FrameOk.bind (FrameOk.occ 1206) (fun _ => FrameOk.map _ (by frame_draw)))
        ?_
    exact fun _ => pureFrame _
  · intro x
    split <;>
        first | exact pureFrame _ | exact FrameOk.bind (FrameOk.occ 1210) (fun _ => by frame_draw)

private theorem sdfFrame (rgn : BitVec 2) : FrameOk (DecodeSDFAttr rgn) := by
  unfold DecodeSDFAttr
  exact FrameOk.bind (FrameOk.bind (FrameOk.occ 1212) (fun _ => by frame_draw)) (fun _ =>
      pureFrame _)

private theorem walkAttrsFrame (w : S1TTWParams) : FrameOk (WalkMemAttrs w.sh w.irgn w.orgn) := by
  unfold WalkMemAttrs
  exact FrameOk.bind (FrameOk.bind (FrameOk.occ 1216) (fun _ => by frame_draw)) fun _ =>
    FrameOk.bind (shareFrame _) fun _ =>
    FrameOk.bind (sdfFrame _) fun _ =>
    FrameOk.bind (sdfFrame _) fun _ => pureFrame _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem s1ttbr_det (r : Regime) (va : BitVec 64) (s : State) (h : isV1Regime r = true) :
    DetH (AArch64_S1TTBR r va) (AArch64_S1TTBR r va) s Eq := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at h <;>
    (unfold AArch64_S1TTBR; det_tac)

private theorem initTableBase {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (h : L4Hyp s s0 va c wp0 w) (ttbr : BitVec 128) (httbr : c.ttbr = ttbr.setWidth 64)
    (v56 : Bool) (h56 : RegsVal (Have56BitPAExt ()) s0 v56)
    (h52 : RegsVal (Have52BitPAExt ()) s0 c.lpa) :
    RegsRuns (AArch64_S1TTBaseAddress w c.regime ttbr) s0 (fun b => b.toNat = c.tableBase0) := by
  intro t ht
  obtain ⟨htg, hd, hds, htx, hps⟩ := initParams h
  let lo := (3 - c.startLevel) * stride c.tgx + granuleBits c.tgx
  let size := c.iaBits - lo + 3
  have hlo : lo ≤ c.iaBits := by
    have hl := startIndex_lo_le (granule_lt_iaBits h.facts)
    dsimp [lo]
    omega
  have hstart := initStartLevel h
  have hflo := startIndex_model c
  change _ = (lo : Int) at hflo
  have hiasize := inputSize_model c w.txsz htx
  have hsize : (c.iaBits : Int) - (lo : Int) + 3 = (size : Int) := by
    dsimp [size]
    rw [Int.ofNat_sub hlo]
  have hmax : max (size : Int) 6 = (max size 6 : Nat) := by omega
  have hg64 : (c.tgx == TGx.TGx_64KB) = isG64 c.tgx := by cases c.tgx <;> rfl
  let wide := c.lpa && isG64 c.tgx && c.ps52
  let base48v := Sail.BitVec.updateSubrange (0#56) 47 1 (Sail.BitVec.extractLsb ttbr 47 1)
  let base52v := Sail.BitVec.updateSubrange (0#56) 51 6
    (Sail.BitVec.extractLsb ttbr 5 2 +++ Sail.BitVec.extractLsb ttbr 47 6)
  let base := if wide then base52v else base48v
  let n := if wide then max size 6 else size
  let v := Align_bits base (_shl_int_general 1 (n : Int))
  have hmodel : AArch64_S1TTBaseAddress w c.regime ttbr t = .ok v t := by
    unfold AArch64_S1TTBaseAddress
    simp only [htg, hd, hds, hstart, hiasize, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hflo, hsize, ← hps, hg64, h56 t ht, h52 t ht, bind, EStateM.bind, pure, EStateM.pure,
      Bool.and_false, Bool.or_false, hmax, v, n, base, wide, base48v, base52v,
      ArmFull.assert, PreSail.assert, Sail.BitVec.length, decide_eq_true_eq]
    by_cases hwide : (c.lpa && isG64 c.tgx && c.ps52) = true <;>
      simp only [hwide, ↓reduceIte] <;> rfl
  refine ⟨v, t, hmodel, Frame.refl t, ?_⟩
  dsimp only [v]
  rw [alignNat]
  unfold Cfg.tableBase0
  change (base.toNat >>> n) <<< n = _
  have hw : (c.lpa && isG64 c.tgx && c.ps52) = wide := rfl
  cases hwide : wide
  · simp only [base, n, hw, hwide, Bool.false_eq_true, ↓reduceIte, base48v, base48, httbr, size, lo]
  · simp only [base, n, hw, hwide, ↓reduceIte, base52v, base52, httbr, size, lo]

theorem init_ok : StInit := by
  intro s s0 va c wp0 w h t ht
  obtain ⟨v56, h56⟩ := feat_regsVal Feature.FEAT_D128 s0
  have h52 : RegsVal (Have52BitPAExt ()) s0 c.lpa := by
    obtain ⟨v, hv⟩ := feat_regsVal Feature.FEAT_LPA s0
    have heq := hv.eq_of_runVal h.facts.lpa h.regs
    subst v
    exact hv
  obtain ⟨ttbr, hr, httbr⟩ := h.facts.ttbr
  have ttbrRun := EvalTo.ofDetH (s1ttbr_det c.regime va s0 h.facts.v1) hr h.regs
  have hUnpriv : HasUnprivileged c.regime = true := by
    have hr := h.facts.v1
    revert hr
    cases c.regime <;> decide
  change Runs (AArch64_S1InitialTTWState w va c.regime SecurityState.SS_NonSecure) t _
  unfold AArch64_S1InitialTTWState
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ 1481) (fun _ => by frame_draw)) ?_)
  intro _ u hu
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ 1482) (fun _ => by frame_draw)) ?_)
  intro _ v hv
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ 1483) (fun _ => by frame_draw)) ?_)
  intro _ q hq
  have hbefore := (hu.trans hv).trans hq
  refine Runs.bind (Runs.regsRuns (RegsRuns.ofEvalTo ttbrRun) (hbefore.1.trans ht) ?_)
  intro r z hz hr'
  subst r
  refine Runs.bind (Runs.regsRuns (initTableBase h ttbr httbr v56 h56 h52) ((hbefore.trans
      hz).1.trans ht) ?_)
  intro b z' hz' hb
  refine Runs.bind (Runs.frameOk (walkAttrsFrame w) ?_)
  intro _ f hf
  refine Runs.pure ⟨((hbefore.trans hz).trans hz').trans hf, ?_⟩
  simp [hUnpriv, initStartLevel h, h.disch]
  split <;> simp [hb]


end IsaWitness.Std.Translate.Proof
