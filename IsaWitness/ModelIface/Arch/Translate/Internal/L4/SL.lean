module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Translate.Internal.Arith

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof

open IsaWitness.Std.Translate

set_option autoImplicit false

-- CORE: the maximum TxSZ gives the strict lower bound needed by the model's first descriptor slice.
private theorem maxTxSZ_granule (tgx : TGx) :
    OkAll (AArch64_MaxTxSZ tgx) (fun m => m + (granuleBits tgx : Int) < 64) := by
  unfold AArch64_MaxTxSZ
  refine OkAll.bind fun b => OkAll.pure ?_
  cases b <;> cases tgx <;> decide

theorem granule_lt_iaBits {s : State} {va : BitVec 64} {c : Cfg} {wp : S1TTWParams}
    (f : CfgFacts s va c wp) : granuleBits c.tgx < c.iaBits := by
  obtain ⟨_, mx, _, hmx, _, htx⟩ := f.txsz
  have h := (maxTxSZ_granule wp.tgx).runVal hmx
  rw [← f.tgx] at h
  rw [← f.txszEq] at htx
  unfold Cfg.iaBits
  omega

theorem startIndex_lo_le {c : Cfg} (hg : granuleBits c.tgx < c.iaBits) :
    (3 - c.startLevel) * stride c.tgx + granuleBits c.tgx ≤ c.iaBits - 1 := by
  let room := c.iaBits - 1 - granuleBits c.tgx
  have hn : 3 - c.startLevel ≤ room / stride c.tgx := by
    unfold Cfg.startLevel
    change 3 - (3 - room / stride c.tgx) ≤ room / stride c.tgx
    generalize room / stride c.tgx = n
    by_cases hn : n ≤ 3 <;> omega
  have h := Nat.le_trans (Nat.mul_le_mul_right (stride c.tgx) hn) (Nat.div_mul_le_self room _)
  dsimp [room] at h
  omega

-- CORE: the model computes walk geometry in Int, while the spec uses bounded Nat subtraction.
theorem inputSize_model (c : Cfg) (txsz : BitVec 6) (htx : txsz.toNat = c.txsz) :
    AArch64_IASize txsz = (c.iaBits : Int) := by
  change (64 : Int) - (txsz.toNat : Int) = ((64 - c.txsz : Nat) : Int)
  have ht64 : c.txsz < 64 := htx ▸ txsz.isLt
  rw [htx, Int.ofNat_sub (by omega : c.txsz ≤ 64)]
  rfl

theorem startIndex_model (c : Cfg) : ((FINAL_LEVEL : Int) - (c.startLevel : Int)) *
    (TGxGranuleBits c.tgx - 3) + TGxGranuleBits c.tgx =
      (((3 - c.startLevel) * stride c.tgx + granuleBits c.tgx : Nat) : Int) := by
  have hsl : c.startLevel ≤ 3 := Nat.sub_le _ _
  have hg : TGxGranuleBits c.tgx = (granuleBits c.tgx : Int) := by cases c.tgx <;> rfl
  have hs : TGxGranuleBits c.tgx - 3 = (stride c.tgx : Int) := by cases c.tgx <;> rfl
  rw [hs, hg]
  simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hsl] <;> rfl

-- CORE: transport the start-level bit slice and table address between Sail and the Nat spec.
theorem sl_ok : StSL := by
  intro s s0 va c wp0 w h _ _ st hlevel hbase t _
  have hgran := granule_lt_iaBits h.facts
  have hproj := h.proj
  simp only [wpProj, Prod.mk.injEq] at hproj
  have htg : w.tgx = c.tgx := hproj.1.trans h.facts.tgx.symm
  have htx : w.txsz.toNat = c.txsz := (congrArg BitVec.toNat hproj.2.1).trans h.facts.txszEq.symm
  have hz : wp0.d128 = 0#1 := by
    have hh := h.facts.zero
    simp_all only [Bool.and_eq_true, beq_iff_eq]
  have hd : w.d128 = 0#1 := hproj.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hz
  let lo := (3 - c.startLevel) * stride c.tgx + granuleBits c.tgx
  let hi := c.iaBits - 1
  have hlo : lo ≤ hi := startIndex_lo_le hgran
  have hia : c.iaBits ≤ 56 := by
    unfold Cfg.iaBits
    obtain ⟨mn, _, hmn, _, hmin, _⟩ := h.facts.txsz
    have hmn8 := (minTxSZ_okAll _ _ _ _).runVal hmn
    rw [← h.facts.txszEq] at hmin
    omega
  have hhi : hi < 64 := by dsimp [hi]; omega
  have hg12 : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  have hwidth : hi - lo + 1 + 3 ≤ 56 := by dsimp [lo, hi] at *; omega
  have hflo := startIndex_model c
  change _ = (lo : Int) at hflo
  have hfhi : AArch64_IASize w.txsz - 1 = (hi : Int) := by
    rw [inputSize_model c w.txsz htx]
    have hpos : 1 ≤ c.iaBits := by omega
    exact (Int.ofNat_sub hpos).symm
  change Runs (AArch64_S1SLTTEntryAddress st.level w va st.baseaddress) t
    (fun a t' => Frame t t' ∧ a.address.toNat = c.descAddr c.startLevel c.tableBase0 va)
  unfold AArch64_S1SLTTEntryAddress
  simp only [htg, hd, hlevel, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, hflo, hfhi]
  have h1 : ((0 ≤b (lo : Int)) && (((lo : Int) ≤b (hi : Int)) && ((hi : Int) <b 64))) = true := by
    have hlow : (0 : Int) ≤ lo := by omega
    have hle : (lo : Int) ≤ hi := by omega
    have hupper : (hi : Int) < 64 := by omega
    simp [hlow, hle, hupper]
  have h2 : (56 ≥b (hi : Int) - (lo : Int) + 1 + 3) = true := by
    have hh : (hi : Int) - (lo : Int) + 1 + 3 ≤ 56 := by omega
    simp [hh]
  refine Runs.bind (Runs.assert h1 ?_)
  refine Runs.bind (Runs.assert h2 ?_)
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ 1501) (fun _ => by frame_draw)) ?_)
  intro x u hu
  refine Runs.pure ⟨hu, ?_⟩
  let a := Sail.Int.toNatChecked (AArch64_IASize w.txsz - 1)
  let b := Sail.Int.toNatChecked (((FINAL_LEVEL : Int) - st.level) *
    (TGxGranuleBits w.tgx - if w.d128 == 1#1 then 4 else 3) + TGxGranuleBits w.tgx)
  let n := Sail.Int.toNatChecked (if w.d128 == 1#1 then 4 else 3)
  have ha : a = hi := by simp [a, hfhi]
  have hb : b = lo := by simp [b, hlevel, htg, hd, hflo]
  have hn : n = 3 := by simp [n, hd]
  have hargs : (a, b, n) = (hi, lo, 3) := by rw [ha, hb, hn]
  let index (p : Nat × Nat × Nat) : BitVec 56 :=
    Sail.BitVec.zeroExtend ((Sail.BitVec.extractLsb va p.1 p.2.1) +++ (Zeros (n := p.2.2))) 56
  change (st.baseaddress.address ||| index (a, b, n)).toNat = _
  rw [hargs]
  change (st.baseaddress.address |||
    Sail.BitVec.zeroExtend ((Sail.BitVec.extractLsb va hi lo) ++ (0#3)) 56).toNat = _
  rw [or_index_toNat _ _ hi lo hlo hwidth, hbase]
  simp [Cfg.descAddr, lo, hi]


end IsaWitness.Std.Translate.Proof
