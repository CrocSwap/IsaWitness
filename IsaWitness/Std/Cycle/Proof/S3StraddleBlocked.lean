module
public import IsaWitness.Std.Cycle.Proof.S3StraddleBridge
public import IsaWitness.Std.Cycle.Proof.S3StraddleAny
import all IsaWitness.Std.Kit.Translate.Internal.Spec

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof.S3StraddleAny IsaWitness.Std.Cycle.Proof.S3StraddleBridge

@[expose] public section

/-! # A straddling access's first byte only faults (plan item 3.6)

An EL0 data access whose bytes do not all share VA bit 55 starts either in the upper half (then `e0pd` holds under
the kernel's `E0PD1`) or just below bit 55 with bits 54..4 set (then it is outside the lower half's input range,
since `TxSZ ≥ 12` without FEAT_D128). Either way every translation alternative of its first byte is a fault. -/

namespace IsaWitness.Std.Cycle.Proof.S3StraddleBlocked
set_option autoImplicit false

/-- Without the 128-bit descriptor format the minimum `TxSZ` is at least 12. -/
theorem minTxSZ_ge (regime : Regime) (ds : BitVec 1) (tgx : TGx) :
    OkRany (AArch64_S1MinTxSZ regime 0#1 ds tgx) (fun m => 12 ≤ m) := by
  unfold AArch64_S1MinTxSZ
  simp only [show (0#1 == 1#1) = false by decide, Bool.and_false]
  repeat' (first
    | (refine OkRany.pure ?_; dsimp only; omega)
    | (refine OkRany.pure ?_; dsimp only; split <;> omega)
    | any_step)
  all_goals (split <;> omega)

/-- The configuration's `TxSZ` is at least 12. -/
theorem txsz_ge {s : State} {va : BitVec 64} {c : Translate.Cfg} (h : cfgAt s va = some c) : 12 ≤ c.txsz := by
  obtain ⟨wp, F⟩ := cfgAt_facts h
  have hd : wp.d128 = 0#1 := by
    have z := F.zero
    simp only [Bool.and_eq_true, beq_iff_eq] at z
    exact z.1.1.1.1.1.1
  obtain ⟨mn, mx, hmn, _, hle, _⟩ := F.txsz
  rw [hd] at hmn
  have h12 : 12 ≤ mn := by
    unfold runVal at hmn
    split at hmn
    · rename_i v u hr; cases hmn; exact minTxSZ_ge _ _ _ _ _ _ hr
    · cases hmn
  rw [F.txszEq]
  omega

/-- A carry into bit 55 from below sets bits 54..4. -/
theorem bit54_of_cross {va : BitVec 64} {i : Nat} (hi : i < 16) (h55 : va.getLsbD 55 = false)
    (h55' : (va + BitVec.ofNat 64 i).getLsbD 55 = true) : va.getLsbD 54 = true := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at *
  have hv := va.isLt
  simp only [Nat.reducePow] at hv
  omega

/-- Bit 54 set, bit 55 clear, and an input range of at most 54 bits: the address is out of the lower range. -/
theorem vaOutOfRange_of_bit54 {c : Translate.Cfg} (a : Access) {va : BitVec 64} (hia : c.iaBits ≤ 54)
    (h55 : va.getLsbD 55 = false) (h54 : va.getLsbD 54 = true) : c.vaOutOfRange a va = true := by
  have htop : 55 ≤ c.addrTop a := by unfold Cfg.addrTop; split <;> (try split) <;> omega
  unfold Cfg.vaOutOfRange
  dsimp only
  rw [ite_eq_right (show ¬ c.addrTop a < c.iaBits by omega)]
  simp only [upperHalf, h55, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq]
  intro hz
  have := congrArg (fun x => x.testBit (54 - c.iaBits)) hz
  simp only [field, Nat.testBit_mod_two_pow, Nat.zero_testBit] at this
  have hlt : 54 - c.iaBits < c.addrTop a + 1 - c.iaBits := by omega
  simp only [BitVec.getLsbD] at h54
  have key : (va.toNat >>> c.iaBits).testBit (54 - c.iaBits) = true := by
    rw [Nat.testBit_shiftRight, show c.iaBits + (54 - c.iaBits) = 54 by omega]; exact h54
  simp [hlt, key] at this

/-- `translate` when the walk is blocked before it starts: one alternative, a level-0 translation fault. -/
theorem translate_blocked {c : Translate.Cfg} (m : PhysMem) (acc : Access) (va : BitVec 64)
    (h : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true) :
    ∀ alt ∈ (Translate.translate c m acc va).alts, ∃ kind level, alt.outcome = .fault kind level := by
  unfold Translate.translate
  simp only [h, ite_true, List.mem_singleton]
  rintro alt rfl
  exact ⟨_, _, rfl⟩

/-- **The first byte of a straddling access only faults.** For an EL0 data access of at most 16 bytes at `va`
whose bytes do not all share bit 55, under the kernel's `E0PD1` (`EL0E0pd1`), every translation alternative of `va`
is a fault, for any memory and access flags. -/
theorem straddle_faults {s : State} {va : BitVec 64} {n : Nat} {c : Translate.Cfg} (hcfg : cfgAt s va = some c)
    (hn : n ≤ 16) (hS : ¬ NoVaRangeStraddle va n) (hk : EL0E0pd1 s.regs) :
    ∀ (m : PhysMem) (acc : Access), ∀ alt ∈ (Translate.translate c m acc va).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  intro m acc
  apply translate_blocked
  cases h55 : va.getLsbD 55
  · obtain ⟨i, hi, hhi⟩ := S3StraddleFault.straddle_hasHigh hS
    have h54 := bit54_of_cross (by omega) h55 hhi
    have hia : c.iaBits ≤ 54 := by have := txsz_ge hcfg; unfold Cfg.iaBits; omega
    simp [vaOutOfRange_of_bit54 acc hia h55 h54]
  · simp [e0pd_of_upper hcfg h55 hk]

end IsaWitness.Std.Cycle.Proof.S3StraddleBlocked

/-! Satisfiability: a straddling access exists (8 bytes at `2^55 - 4`), and its first byte has bit 54 set. -/
example : ¬ IsaWitness.Std.Cycle.Proof.NoVaRangeStraddle (0x007FFFFFFFFFFFFC#64) 8 := by
  unfold IsaWitness.Std.Cycle.Proof.NoVaRangeStraddle; decide
