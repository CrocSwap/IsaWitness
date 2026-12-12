/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadCasesInst
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmevStop
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn14_op3_op1ne3
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn14_op3_lo
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn14_op3_h11f
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn14_op3_hN

/-!
# DISPRES W2: `crn = 14, op0 = 3` read case (PMEV counters / type registers)

Routing by the dispatch's own field tests: `op1 ≠ 3`, then `op1 = 3` with `CRm<3:2>` outside `{10, 11}` (`lo`),
`CRm = 15, op2 = 7` (`PMCCFILTR_EL0`, `h11f`), and otherwise the PMEV event-counter / type-register arm, which needs the
no-normal-return fact for the AutoGen head (lane-a3's `noOk_autoGenRead_pmev`). Its Int range premises are met on the
low bits (`crm % 16`, `op2 % 8`), which the encoding fields only see (`integer_subrange_*_emod`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- `BitVec.ofInt w` only sees `x` modulo any multiple of `2 ^ w`. -/
theorem bv_ofInt_emod (w : Nat) (m : Int) (h : (2 : Int) ^ w ∣ m) (x : Int) :
    BitVec.ofInt w x = BitVec.ofInt w (x % m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have h' : (((2 ^ w : Nat)) : Int) ∣ m := by rw [Int.natCast_pow]; exact h
  rw [Int.emod_emod_of_dvd x h']

theorem integer_subrange_30_emod (x : Int) : integer_subrange x 3 0 = integer_subrange (x % 32) 3 0 := by
  simp only [integer_subrange, get_slice_int]
  rw [bv_ofInt_emod _ 32 (by decide) x]

theorem integer_subrange_32_emod (x : Int) : integer_subrange x 3 2 = integer_subrange (x % 32) 3 2 := by
  simp only [integer_subrange, get_slice_int]
  rw [bv_ofInt_emod _ 32 (by decide) x]

theorem integer_subrange_10_emod (x : Int) : integer_subrange x 1 0 = integer_subrange (x % 32) 1 0 := by
  simp only [integer_subrange, get_slice_int]
  rw [bv_ofInt_emod _ 32 (by decide) x]

theorem integer_subrange_20_emod (x : Int) : integer_subrange x 2 0 = integer_subrange (x % 32) 2 0 := by
  simp only [integer_subrange, get_slice_int]
  rw [bv_ofInt_emod _ 32 (by decide) x]

/-! The routing table on the low five bits of `crm` and `op2`. -/

theorem crn14_t1 : ∀ n : Nat, n < 32 → integer_subrange ((n : Int) % 16) 3 0 = integer_subrange (n : Int) 3 0 := by
  decide +kernel

theorem crn14_t2 : ∀ q : Nat, q < 32 → integer_subrange ((q : Int) % 8) 2 0 = integer_subrange (q : Int) 2 0 := by
  decide +kernel

theorem crn14_t3a : ∀ n : Nat, n < 32 →
    (Sail.BitVec.castWidth (m := 2) (integer_subrange (n : Int) 3 2) == 0b10#2) = true → 8 ≤ (n : Int) % 16 := by
  decide +kernel

theorem crn14_t3b : ∀ n : Nat, n < 32 →
    (Sail.BitVec.castWidth (m := 2) (integer_subrange (n : Int) 3 2) == 0b11#2) = true → 8 ≤ (n : Int) % 16 := by
  decide +kernel

theorem crn14_t4a : ∀ n : Nat, n < 32 → (n : Int) % 16 = 15 →
    (Sail.BitVec.castWidth (m := 2) (integer_subrange (n : Int) 3 2) == 0b10#2) = false := by
  decide +kernel

theorem crn14_t4b : ∀ n : Nat, n < 32 → (n : Int) % 16 = 15 →
    (Sail.BitVec.castWidth (m := 2) (integer_subrange (n : Int) 3 2) == 0b11#2) = true := by
  decide +kernel

theorem crn14_t5 : ∀ n : Nat, n < 32 → ∀ q : Nat, q < 32 → (n : Int) % 16 = 15 → (q : Int) % 8 = 7 →
    (Sail.BitVec.castWidth (m := 5) ((integer_subrange (n : Int) 1 0) +++ (integer_subrange (q : Int) 2 0))
      != 0b11111#5) = false := by
  decide +kernel

/-- The routing facts at arbitrary `crm`, `op2`. -/
theorem crn14_fields (crm op2 : Int) :
    integer_subrange (crm % 16) 3 0 = integer_subrange crm 3 0 ∧
    integer_subrange (op2 % 8) 2 0 = integer_subrange op2 2 0 ∧
    (((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) = true ∨
        (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2) = true) →
      8 ≤ crm % 16) ∧
    (crm % 16 = 15 → op2 % 8 = 7 →
      (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) = false ∧
      (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2) = true ∧
      (Sail.BitVec.castWidth (m := 5) ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0))
        != 0b11111#5) = false) := by
  have hn0 : 0 ≤ crm % 32 := Int.emod_nonneg _ (by decide)
  have hq0 : 0 ≤ op2 % 32 := Int.emod_nonneg _ (by decide)
  have hn32 : (crm % 32).toNat < 32 := by omega
  have hq32 : (op2 % 32).toNat < 32 := by omega
  have t1 := crn14_t1 _ hn32
  have t2 := crn14_t2 _ hq32
  have t3a := crn14_t3a _ hn32
  have t3b := crn14_t3b _ hn32
  have t4a := crn14_t4a _ hn32
  have t4b := crn14_t4b _ hn32
  have t5 := crn14_t5 _ hn32 _ hq32
  rw [Int.toNat_of_nonneg hn0] at t1 t3a t3b t4a t4b t5
  rw [Int.toNat_of_nonneg hq0] at t2 t5
  rw [show crm % 32 % 16 = crm % 16 by omega] at t1 t3a t3b t4a t4b t5
  rw [show op2 % 32 % 8 = op2 % 8 by omega] at t2 t5
  rw [← integer_subrange_30_emod] at t1
  rw [← integer_subrange_20_emod] at t2
  rw [← integer_subrange_32_emod] at t3a t3b t4a t4b
  rw [← integer_subrange_10_emod, ← integer_subrange_20_emod] at t5
  exact ⟨t1, t2, fun h => h.elim t3a t3b, fun h15 h7 => ⟨t4a h15, t4b h15, t5 h15 h7⟩⟩

/-- The PMEV arm of `crn = 14, op0 = 3`, as lane-c's `wrapRead_crn14_op3_hN` gives it. -/
abbrev Crn14HN (W : Footprint) (sX : State) : Prop :=
  ∀ (op0 op1 crn crm op2 t : Int), 0 ≤ t ∧ t ≤ 31 →
    (∀ el : BitVec 2, G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
        (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)) →
    crn = 14 → op0 = 3 → op1 = 3 → GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t)

/-- `crn = 14, op0 = 3`, given the PMEV arm. -/
theorem readCase_crn14_op3_of_hN {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hN : Crn14HN W sX) :
    ReadCase W sX 14 3 := by
  intro op0 op1 crn crm op2 t ht hAG hk hv
  have hFp := ctx.fp; have ha64 := ctx.a64; have hd := ctx.wd; have hT := ctx.t3; have hP := ctx.perf
  have hS := ctx.spm
  by_cases h1 : op1 = 3
  case neg => exact wrapRead_crn14_op3_op1ne3 hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1
  obtain ⟨e30, e20, hr, hx⟩ := crn14_fields crm op2
  by_cases hAB : (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) = true ∨
      (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2) = true
  case neg =>
    simp only [not_or, Bool.not_eq_true] at hAB
    exact wrapRead_crn14_op3_lo hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 hAB.1 hAB.2
  by_cases hc : crm % 16 = 15 ∧ op2 % 8 = 7
  · obtain ⟨hA, hB, hL⟩ := hx hc.1 hc.2
    exact wrapRead_crn14_op3_h11f hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 hA hB hL
  refine hN op0 op1 crn crm op2 t ht (fun el => ?_) hk hv h1
  have h8 := hr hAB
  have h16 : crm % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  have h8' : 0 ≤ op2 % 8 ∧ op2 % 8 ≤ 7 := ⟨Int.emod_nonneg _ (by decide), by omega⟩
  have h := noOk_autoGenRead_pmev ctx (crm % 16) (op2 % 8) t ht ⟨h8, by omega⟩ h8' hc el
  subst hk hv h1
  rw [e30, e20] at h
  exact h

/-- **`crn = 14, op0 = 3` closed.** -/
theorem readCase_crn14_op3 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) : ReadCase W sX 14 3 :=
  readCase_crn14_op3_of_hN ctx fun op0 op1 crn crm op2 t ht hNo hk hv h1 =>
    wrapRead_crn14_op3_hN ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hNo hk hv h1

end

end IsaWitness.Std.Cycle.Proof.SysGen
