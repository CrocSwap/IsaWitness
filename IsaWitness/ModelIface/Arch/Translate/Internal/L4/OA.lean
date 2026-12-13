module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof

open IsaWitness.Std.Translate

set_option autoImplicit false

-- CORE: dependent concatenation of the two Sail slices, followed by Nat arithmetic.
private theorem stageSlices (pa : BitVec 56) (va : BitVec 64) (n : Nat) (hn : 0 < n) (hn' : n ≤ 55)
    :
    (Sail.BitVec.castWidth (m := 56)
      ((Sail.BitVec.extractLsb pa 55 n) +++ (Sail.BitVec.extractLsb va (n - 1) 0))).toNat =
      ((pa.toNat >>> n) <<< n) ||| (va.toNat % 2 ^ n) := by
  have hw : 55 - n + 1 + (n - 1 - 0 + 1) = 56 := by omega
  have hhi : 55 - n + 1 = 56 - n := by omega
  have hlo : n - 1 + 1 = n := by omega
  have hpa : pa.toNat >>> n < 2 ^ (56 - n) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : n ≤ 56)]
    exact pa.isLt
  unfold Sail.BitVec.castWidth
  rw [dite_eq_left hw]
  have castNat {m k : Nat} (hk : m = k) (v : BitVec m) : (hk ▸ v : BitVec k).toNat = v.toNat := by
    subst k
    rfl
  simp only [castNat, BitVec.toNat_append, Sail.BitVec.extractLsb,
    BitVec.extractLsb_toNat, Nat.sub_zero, hhi, hlo, Nat.shiftRight_eq_div_pow, Nat.pow_zero,
        Nat.div_one]
  have hs : (pa.toNat / 2 ^ n) % 2 ^ (56 - n) = pa.toNat / 2 ^ n :=
    Nat.mod_eq_of_lt (by simpa only [Nat.shiftRight_eq_div_pow] using hpa)
  rw [hs]

private theorem leafLevelCases (c : Cfg) (L : Nat)
    (hlegal : L = 3 ∨ c.blockOK L = true) : L = 1 ∨ L = 2 ∨ L = 3 := by
  cases htg : c.tgx <;> simp [Cfg.blockOK, htg] at hlegal <;> omega

private theorem stageWidthBounds (c : Cfg) (L : Nat) (d : BitVec 64)
    (hlegal : L = 3 ∨ c.blockOK L = true) :
    let n := granuleBits c.tgx + stride c.tgx * (3 - L) +
      (if c.contiguous L d.toNat then contiguousLog c.tgx L else 0)
    0 < n ∧ n ≤ 55 := by
  rcases leafLevelCases c L hlegal with rfl | rfl | rfl <;> cases htg : c.tgx <;>
    cases hc : c.contiguous _ d.toNat <;>
    simp_all [granuleBits, stride, Cfg.blockOK, Cfg.contiguous, contiguousLog, isG4, isG16, isG64]
        <;> decide

private theorem stageContiguousSize (c : Cfg) (L : Nat) (d : BitVec 64) (s : State)
    (hlegal : L = 3 ∨ c.blockOK L = true) (hc : c.contiguous L d.toNat = true) :
    ContiguousSize 0#1 c.tgx (L : Int) s = .ok (contiguousLog c.tgx L : Int) s := by
  rcases leafLevelCases c L hlegal with rfl | rfl | rfl <;> cases htg : c.tgx <;>
    simp_all [Cfg.blockOK, Cfg.contiguous, contiguousLog, isG4, isG16, isG64] <;> rfl

-- CORE: validate both output slices and preserve the frame across the two dead oracle draws.
theorem oa_ok : StOA := by
  intro s s0 va c wp0 w h L d ns hlegal hlevel hbase hcont t _
  have htg : w.tgx = c.tgx := (congrArg Prod.fst h.proj).trans h.facts.tgx.symm
  let bits := granuleBits c.tgx + stride c.tgx * (3 - L)
  let extra := if c.contiguous L d.toNat then contiguousLog c.tgx L else 0
  have hsize : TranslationSize 0#1 c.tgx (L : Int) = (bits : Int) := by
    rcases leafLevelCases c L hlegal with rfl | rfl | rfl <;> cases ht : c.tgx <;>
      simp [bits, ht, TranslationSize, FINAL_LEVEL, TGxGranuleBits, granuleBits, stride]
  have hcontRun (u : State) :
      (if ns.contiguous == 1#1 then ContiguousSize 0#1 c.tgx (L : Int) else pure 0) u =
        .ok (extra : Int) u := by
    rw [hcont]
    cases hc : c.contiguous L d.toNat
    · simp [extra, hc]
      rfl
    · simpa [extra, hc] using stageContiguousSize c L d u hlegal hc
  have hbounds : 0 < bits + extra ∧ bits + extra ≤ 55 := stageWidthBounds c L d hlegal
  have hassert1 : ((0 ≤b (bits : Int) + (extra : Int)) && ((bits : Int) + (extra : Int) ≤b 55)) =
      true := by
    obtain ⟨hl, hh⟩ := hbounds
    have h0 : (0 : Int) ≤ (bits : Int) + (extra : Int) := by omega
    have h55 : (bits : Int) + (extra : Int) ≤ 55 := by omega
    simp [h0, h55]
  have hassert2 : (0 ≤b (bits : Int) + (extra : Int) - 1) = true := by
    have hl := hbounds.1
    have h0 : (1 : Int) ≤ (bits : Int) + (extra : Int) := by omega
    simp [h0]
  change Runs (StageOA va 0#1 w.tgx ns) t
    (fun oa u => Frame t u ∧ oa.address.toNat = c.outputAddr L (c.leafBase L d.toNat) d.toNat va)
  unfold StageOA
  simp only [htg, hlevel, hsize]
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ 1246) (fun _ => by frame_draw)) ?_)
  intro x u hu
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ 1247) (fun _ => by frame_draw)) ?_)
  intro _ v hv
  refine Runs.bind ⟨(extra : Int), v, hcontRun v, ?_⟩
  refine Runs.bind (Runs.assert hassert1 ?_)
  refine Runs.bind (Runs.assert hassert2 ?_)
  refine Runs.pure ⟨hu.trans hv, ?_⟩
  let n := bits + extra
  let modelBits := TranslationSize 0#1 w.tgx ns.level + (extra : Int)
  have hm : modelBits = (n : Int) := by simp [modelBits, n, htg, hlevel, hsize, Int.natCast_add]
  have hi : Sail.Int.toNatChecked modelBits = n := by simp [hm]
  have hlo : Sail.Int.toNatChecked (modelBits - 1) = n - 1 := by
    have hp : 0 < n := hbounds.1
    rw [hm]
    have he : (n : Int) - 1 = ((n - 1 : Nat) : Int) := by omega
    rw [he]
    simp
  let result (p : Nat × Nat) : BitVec 56 := Sail.BitVec.castWidth (m := 56)
    (Sail.BitVec.extractLsb ns.baseaddress.address 55 p.1 +++ Sail.BitVec.extractLsb va p.2 0)
  have hpair : (Sail.Int.toNatChecked modelBits, Sail.Int.toNatChecked (modelBits - 1)) = (n, n - 1)
      := by
    rw [hi, hlo]
  change (result (Sail.Int.toNatChecked modelBits, Sail.Int.toNatChecked (modelBits - 1))).toNat = _
  rw [hpair]
  change (Sail.BitVec.castWidth (m := 56)
    (Sail.BitVec.extractLsb ns.baseaddress.address 55 n +++ Sail.BitVec.extractLsb va (n - 1)
        0)).toNat = _
  rw [stageSlices _ _ _ hbounds.1 hbounds.2, hbase]
  rfl


end IsaWitness.Std.Translate.Proof
