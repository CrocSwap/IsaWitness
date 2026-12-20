/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C015a
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GprTagLeaves
public noncomputable section
/-!
# D2758: Close Branch-GCS, MTE-Tag, and AdvSIMD/PAC `memop` leaves under `ExecuteA64`
-/

open Lean Meta Elab Tactic Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

set_option Elab.async false
set_option maxRecDepth 100000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

elab "mr_direct" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let t ← whnfR t
  unless t.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.MemReify 2 do
    throwError "mr_direct: expected MemReify, got {t}"
  let pf ← Direct.buildMR (t.getArg! 1) (t.getArg! 0)
  closeMainGoal `mr_direct pf

/-! ## Family 2: `AArch64_MemTag_set`, `AArch64_MemTag_read`, and all 9 MTE tag execute functions -/

private theorem origS_abort_bind {B : OPred} {α : Type} (va : BitVec 64) (f : FaultRecord)
    (k : Unit → M α) (hmr : ∀ u, MemReify (k u)) :
    OrigS OEL0S OEL0S B ((AArch64_Abort va f : M Unit) >>= k) := by
  have h0 : OrigS OEL0S OEL0S OFF (AArch64_Abort va f) :=
    ⟨⟨(GenN.ArmFull.Functions.AArch64_Abort va f).1.1,
      fun s m u hu hside => (GenN.ArmFull.Functions.AArch64_Abort va f).1.2 s m u (ors_ST _ _ _ _ hu rfl) hside⟩,
     fun s m u hu hside e t herr hsee =>
      (GenN.ArmFull.Functions.AArch64_Abort va f).2 s m u (ors_ST _ _ _ _ hu rfl) hside e t herr hsee⟩
  exact origS_bind_noret _ _ h0 hmr

private theorem alignBits_toNat_c (x : BitVec 64) (n : Nat) :
    (Align_bits x (n : Int)).toNat = x.toNat / n * n := by
  have fdiv : fdiv_int (Int.ofNat x.toNat) (n : Int) = Int.ofNat (x.toNat / n) := by
    have nx : ¬ (x.toNat : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    have nn : ¬ (n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    simp [fdiv_int, nx, nn, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
  have below : x.toNat / n * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
  unfold Align_bits Align_int
  rw [show Sail.BitVec.toNatInt x = Int.ofNat x.toNat from rfl, fdiv]
  change (Sail.BitVec.castWidth (Slice_int (Int.ofNat (x.toNat / n * n)) 0 64) : BitVec 64).toNat = _
  simp only [Slice_int]
  have cw : ∀ {w1 w2 : Nat} (v : BitVec w1) (h : w1 = w2),
      (Sail.BitVec.castWidth (m := w2) v).toNat = v.toNat := by
    intro w1 w2 v h; subst h; simp [Sail.BitVec.castWidth]
  rw [cw _ rfl, cw _ rfl]
  have below65 : x.toNat / n * n < 2 ^ 65 := Nat.lt_trans below (by decide)
  simp only [get_slice_int, show Sail.Int.toNatChecked 0 = 0 by decide, BitVec.extractLsb'_toNat,
             Nat.shiftRight_zero]
  change (BitVec.ofInt 65 ((x.toNat / n * n : Nat) : Int)).toNat % 2 ^ 64 = _
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt below65,
             Nat.mod_eq_of_lt below]

private theorem isAligned_toNat {addr : BitVec 64} {n : Nat}
    (h : IsAligned__1 addr (n : Int) = true) : addr.toNat = addr.toNat / n * n := by
  unfold IsAligned__1 at h
  have heq := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [alignBits_toNat_c] at heq
  exact heq

private theorem isAligned_of_toNat {addr : BitVec 64} {n : Nat}
    (h : addr.toNat = addr.toNat / n * n) : IsAligned__1 addr (n : Int) = true := by
  unfold IsAligned__1
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [alignBits_toNat_c]
  exact h

private theorem isAligned_8_of_16 {addr : BitVec 64} (h : IsAligned__1 addr TAG_GRANULE = true) :
    IsAligned__1 addr (8 : Nat) = true := by
  have h1 := isAligned_toNat (n := 16) h
  exact isAligned_of_toNat (n := 8) (by omega)

private theorem isAligned_add8_of_16 {addr : BitVec 64} (h : IsAligned__1 addr TAG_GRANULE = true) :
    IsAligned__1 (BitVec.addInt addr 8) (8 : Nat) = true := by
  have h1 := isAligned_toNat (n := 16) h
  have h2 : (BitVec.addInt addr 8).toNat = (addr.toNat + 8) % 2 ^ 64 := by
    change (addr + BitVec.ofInt 64 8).toNat = (addr.toNat + 8) % 2 ^ 64
    rw [BitVec.toNat_add]; rfl
  exact isAligned_of_toNat (n := 8) (by rw [h2]; omega)

private theorem isAligned_add16_of_16 {addr : BitVec 64} (h : IsAligned__1 addr TAG_GRANULE = true) :
    IsAligned__1 (BitVec.addInt addr TAG_GRANULE) (16 : Nat) = true := by
  have h1 := isAligned_toNat (n := 16) h
  have h2 : (BitVec.addInt addr TAG_GRANULE).toNat = (addr.toNat + 16) % 2 ^ 64 := by
    change (addr + BitVec.ofInt 64 16).toNat = (addr.toNat + 16) % 2 ^ 64
    rw [BitVec.toNat_add]; rfl
  exact isAligned_of_toNat (n := 16) (by rw [h2]; omega)

theorem origS_memTag_set
    (address : BitVec 64) (accdesc_in : AccessDescriptor) (value_name : BitVec 4)
    (hacc : accGprTagB accdesc_in = true) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.AArch64_MemTag_set address accdesc_in value_name) := by
  unfold _root_.ArmFull.Functions.AArch64_MemTag_set
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  cases hal : IsAligned__1 address TAG_GRANULE
  · simp only [Bool.not_false, ite_true, bind_assoc]
    refine origS_bind OEL0S _ _ (by o_prove) (fun f => ?_)
    exact origS_abort_bind _ f _ (fun _ => by mr_direct)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
    refine origS_bind OEL0S _ _ (by o_prove) (fun w1 => ?_)
    cases w1
    · simp only [Bool.false_eq_true, ite_false, pure_bind]
      refine origS_bind OEL0S _ _ (origS_translateAddress_gprTag address accdesc_in TAG_GRANULE hacc) (fun _ => ?_)
      o_prove
    · simp only [ite_true, bind_assoc, pure_bind]
      refine origS_bind OEL0S _ _ (by o_prove) (fun w2 => ?_)
      refine origS_bind OEL0S _ _
        (origS_translateAddress_gprTag address { accdesc_in with tagaccess := w2 } TAG_GRANULE hacc) (fun _ => ?_)
      o_prove

theorem origS_memTag_read
    (address : BitVec 64) (accdesc_in : AccessDescriptor)
    (hacc : accGprTagB accdesc_in = true) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.AArch64_MemTag_read address accdesc_in) := by
  unfold _root_.ArmFull.Functions.AArch64_MemTag_read
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun w0 => ?_)
  cases w0
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    refine origS_bind OEL0S _ _ (origS_translateAddress_gprTag address accdesc_in TAG_GRANULE hacc) (fun _ => ?_)
    o_prove
  · simp only [ite_true, bind_assoc, pure_bind]
    refine origS_bind OEL0S _ _ (by o_prove) (fun w1 => ?_)
    refine origS_bind OEL0S _ _
      (origS_translateAddress_gprTag address { accdesc_in with tagaccess := w1 } TAG_GRANULE hacc) (fun _ => ?_)
    o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcgettagarray (n : Nat) (t : Nat) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcgettagarray n t) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcgettagarray
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  simp (config := { decide := true }) only [hEL, beq_self_eq_true, ite_true]
  exact origS_bind_noret _ _ (by o_prove) (fun _ => by mr_direct)

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagarray (n : Nat) (t : Nat) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagarray n t) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagarray
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  simp (config := { decide := true }) only [hEL, beq_self_eq_true, ite_true]
  exact origS_bind_noret _ _ (by o_prove) (fun _ => by mr_direct)

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagandzeroarray (n : Nat) (t : Nat) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagandzeroarray n t) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagandzeroarray
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  simp (config := { decide := true }) only [hEL, beq_self_eq_true, ite_true]
  exact origS_bind_noret _ _ (by o_prove) (fun _ => by mr_direct)

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcgettag
    (n : Nat) (offset : BitVec 64) (t : Nat) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcgettag n offset t) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcgettag
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind_post_gen _ _ _ (Builders.CreateAccDescLDGSTG .MemOp_LOAD) (by o_prove)
    (fun _ => by mr_direct) (fun acc ⟨hacc, _⟩ => ?_)
  refine origS_bind OEL0S _ _ (origS_memTag_read _ acc hacc) (fun _ => ?_)
  o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpost
    (n : Nat) (offset : BitVec 64) (postindex : Bool) (t : Nat) (writeback : Bool) (zero_data : Bool) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpost n offset postindex t writeback zero_data) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpost
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind_post_gen _ _ _ (Builders.CreateAccDescLDGSTG .MemOp_STORE) (by o_prove)
    (fun _ => by mr_direct) (fun acc ⟨hacc, hw⟩ => ?_)
  have hwrite : acc.write = true := hw rfl
  cases zero_data
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
    o_prove
  · simp only [ite_true, bind_assoc, pure_bind]
    cases hal : IsAligned__1 (if (!postindex) = true then _ + offset else _) TAG_GRANULE
    · simp only [Bool.not_false, ite_true, bind_assoc]
      refine origS_bind OEL0S _ _ (by o_prove) (fun f => ?_)
      exact origS_abort_bind _ f _ (fun _ => by mr_direct)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
      refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 16 acc _ hacc hwrite hal) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
      o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagandzerodatapost
    (n : Nat) (offset : BitVec 64) (postindex : Bool) (t : Nat) (writeback : Bool) (zero_data : Bool) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagandzerodatapost n offset postindex t writeback zero_data) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagandzerodatapost
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind_post_gen _ _ _ (Builders.CreateAccDescLDGSTG .MemOp_STORE) (by o_prove)
    (fun _ => by mr_direct) (fun acc ⟨hacc, hw⟩ => ?_)
  have hwrite : acc.write = true := hw rfl
  cases zero_data
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
    o_prove
  · simp only [ite_true, bind_assoc, pure_bind]
    cases hal : IsAligned__1 (if (!postindex) = true then _ + offset else _) TAG_GRANULE
    · simp only [Bool.not_false, ite_true, bind_assoc]
      refine origS_bind OEL0S _ _ (by o_prove) (fun f => ?_)
      exact origS_abort_bind _ f _ (fun _ => by mr_direct)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
      refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 16 acc _ hacc hwrite hal) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
      o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpairpost
    (n : Nat) (offset : BitVec 64) (postindex : Bool) (t : Nat) (writeback : Bool) (zero_data : Bool) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpairpost n offset postindex t writeback zero_data) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpairpost
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind_post_gen _ _ _ (Builders.CreateAccDescLDGSTG .MemOp_STORE) (by o_prove)
    (fun _ => by mr_direct) (fun acc ⟨hacc, hw⟩ => ?_)
  have hwrite : acc.write = true := hw rfl
  cases zero_data
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
    o_prove
  · simp only [ite_true, bind_assoc, pure_bind]
    cases hal : IsAligned__1 (if (!postindex) = true then _ + offset else _) TAG_GRANULE
    · simp only [Bool.not_false, ite_true, bind_assoc]
      refine origS_bind OEL0S _ _ (by o_prove) (fun f => ?_)
      exact origS_abort_bind _ f _ (fun _ => by mr_direct)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc]
      refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 16 acc _ hacc hwrite hal) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 16 acc _ hacc hwrite (isAligned_add16_of_16 hal)) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
      o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpairandzerodatapost
    (n : Nat) (offset : BitVec 64) (postindex : Bool) (t : Nat) (writeback : Bool) (zero_data : Bool) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpairandzerodatapost n offset postindex t writeback zero_data) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettagpairandzerodatapost
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind_post_gen _ _ _ (Builders.CreateAccDescLDGSTG .MemOp_STORE) (by o_prove)
    (fun _ => by mr_direct) (fun acc ⟨hacc, hw⟩ => ?_)
  have hwrite : acc.write = true := hw rfl
  cases zero_data
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
    o_prove
  · simp only [ite_true, bind_assoc, pure_bind]
    cases hal : IsAligned__1 (if (!postindex) = true then _ + offset else _) TAG_GRANULE
    · simp only [Bool.not_false, ite_true, bind_assoc]
      refine origS_bind OEL0S _ _ (by o_prove) (fun f => ?_)
      exact origS_abort_bind _ f _ (fun _ => by mr_direct)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc]
      refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 16 acc _ hacc hwrite hal) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 16 acc _ hacc hwrite (isAligned_add16_of_16 hal)) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
      o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettaganddatapairpost
    (n : Nat) (offset : BitVec 64) (postindex : Bool) (t : Nat) (t2 : Nat) (writeback : Bool) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettaganddatapairpost n offset postindex t t2 writeback) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcsettaganddatapairpost
  simp only [bind_assoc]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind_post_gen _ _ _ (Builders.CreateAccDescLDGSTG .MemOp_STORE) (by o_prove)
    (fun _ => by mr_direct) (fun acc ⟨hacc, hw⟩ => ?_)
  have hwrite : acc.write = true := hw rfl
  cases hal : IsAligned__1 (if (!postindex) = true then _ + offset else _) TAG_GRANULE
  · simp only [Bool.not_false, ite_true, bind_assoc]
    refine origS_bind OEL0S _ _ (by o_prove) (fun f => ?_)
    exact origS_abort_bind _ f _ (fun _ => by mr_direct)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
    refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 8 acc _ hacc hwrite (isAligned_8_of_16 hal)) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (origS_mem_set_gprTag _ 8 acc _ hacc hwrite (isAligned_add8_of_16 hal)) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (origS_memTag_set _ acc _ hacc) (fun _ => ?_)
    o_prove

/-! ## Family 4: 4 AdvSIMD/PAC `memop` execute functions (defEq-reducible `match` guards) -/

def isLoadOrStore : MemOp → Bool
  | .MemOp_LOAD => true
  | .MemOp_STORE => true
  | .MemOp_PREFETCH => false

def isValidRep (replicate : Bool) : MemOp → Bool
  | .MemOp_LOAD => true
  | .MemOp_STORE => !replicate
  | .MemOp_PREFETCH => false

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_pac
    (memop : MemOp) (n : Nat) (nontemporal : Bool) (offset : BitVec 64)
    (t : Nat) (tagchecked : Bool) (use_key_a : Bool) (wback__arg : Bool)
    (hmem : memop = .MemOp_LOAD) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_pac
        memop n nontemporal offset t tagchecked use_key_a wback__arg) := by
  subst hmem
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_pac
  o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb
    (datasize : Nat) (elements : Int) (esize : Nat) (m : Int) (memop : MemOp)
    (n : Nat) (nontemporal : Bool) (rpt : Nat) (selem : Nat) (t : Nat)
    (tagchecked : Bool) (wback : Bool)
    (hmem : isLoadOrStore memop = true) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb
        datasize elements esize m memop n nontemporal rpt selem t tagchecked wback) := by
  cases memop
  · unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb; o_prove
  · unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb; o_prove
  · cases hmem

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb
    (datasize : Nat) (esize : Nat) (index : Int) (m : Int) (memop : MemOp)
    (n : Nat) (nontemporal : Bool) (replicate : Bool) (selem : Nat) (t__arg : Nat)
    (tagchecked : Bool) (wback : Bool)
    (hrep : isValidRep replicate memop = true) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb
        datasize esize index m memop n nontemporal replicate selem t__arg tagchecked wback) := by
  cases memop
  · unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb; o_prove
  · cases replicate
    · unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb; o_prove
    · cases hrep
  · cases hrep

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb_ordered
    (datasize : Nat) (esize : Nat) (index : Int) (m : Int) (memop : MemOp)
    (n : Nat) (replicate : Bool) (selem : Nat) (t__arg : Nat)
    (tagchecked : Bool) (wback : Bool)
    (hrep : isValidRep replicate memop = true) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb_ordered
        datasize esize index m memop n replicate selem t__arg tagchecked wback) := by
  cases memop
  · unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb_ordered; o_prove
  · cases replicate
    · unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb_ordered; o_prove
    · cases hrep
  · cases hrep

/-! ## Helper: prove AdvSIMD vector decoders by splitting on `L : BitVec 1` (and `opcode : BitVec 3` when `L = 0#1`) -/

private theorem ite_bind_m {α β : Type} (c : Prop) [Decidable c] (t e : M α) (f : α → M β) :
    ((if c then t else e) >>= f) = if c then (t >>= f) else (e >>= f) := by
  split <;> rfl

private theorem sailThrow_bind_m {α β : Type} (e : ArmFull.exception) (f : α → M β) :
    (ArmFull.sailThrow e >>= f) = ArmFull.sailThrow e := rfl

private theorem bv1_cases {P : BitVec 1 → Prop} (h0 : P 0#1) (h1 : P 1#1) (x : BitVec 1) : P x := by
  rcases x with ⟨n, hn⟩
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · exact h0
  · exact h1

private theorem bv3_cases {P : BitVec 3 → Prop}
    (h0 : P 0#3) (h1 : P 1#3) (h2 : P 2#3) (h3 : P 3#3)
    (h4 : P 4#3) (h5 : P 5#3) (h6 : P 6#3) (h7 : P 7#3) (x : BitVec 3) : P x := by
  rcases x with ⟨n, hn⟩
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct in
private meta def proveAdvSimdDecoder (f : Name) : CommandElabM Unit := do
  let lemName := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f
  if (← getEnv).contains lemName then return
  let some ci := (← getEnv).find? f | throwError "unknown {f}"
  let (ty, val) ← liftTermElabM do
    forallTelescope ci.type fun xs _ => do
      let call := mkAppN (mkConst f) xs
      let goalTy ← mkAppM ``OrigS #[eE, eE, eE, call]
      let mut idxL? : Option Nat := none
      let mut idxOp? : Option Nat := none
      for i in [:xs.size] do
        let d ← xs[i]!.fvarId!.getDecl
        if d.userName == `L then idxL? := some i
        if d.userName == `opcode && (← isDefEq d.type (mkApp (mkConst ``BitVec) (mkNatLit 3))) then
          idxOp? := some i
      let some idxL := idxL? | throwError "no L param in {f}"
      let xL := xs[idxL]!
      let absL ← mkLambdaFVars #[xL] goalTy
      let runTacticOn (target : Expr) : MetaM Expr := do
        let g ← mkFreshExprMVar target
        let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Term.withoutErrToSorry do
          Lean.Elab.Tactic.run g.mvarId! <| Lean.Elab.Tactic.withoutRecover do
            Lean.Elab.Tactic.evalTactic (← `(tactic| (
              unfold $(mkIdent f)
              simp (config := { decide := true, zeta := true }) only [
                show (Sail.BitVec.extractLsb (0 : BitVec 3) 2 1).toNat = 0 from rfl, show (Sail.BitVec.extractLsb (1 : BitVec 3) 2 1).toNat = 0 from rfl, show (Sail.BitVec.extractLsb (2 : BitVec 3) 2 1).toNat = 1 from rfl, show (Sail.BitVec.extractLsb (3 : BitVec 3) 2 1).toNat = 1 from rfl, show (Sail.BitVec.extractLsb (4 : BitVec 3) 2 1).toNat = 2 from rfl, show (Sail.BitVec.extractLsb (5 : BitVec 3) 2 1).toNat = 2 from rfl, show (Sail.BitVec.extractLsb (6 : BitVec 3) 2 1).toNat = 3 from rfl, show (Sail.BitVec.extractLsb (7 : BitVec 3) 2 1).toNat = 3 from rfl,
                show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl, bind_assoc, pure_bind, ite_bind_m, sailThrow_bind_m, ite_true, ite_false,
                Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
                Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, beq_self_eq_true, bne_iff_ne]
              o_prove)))
        unless gs.isEmpty do throwError "proveBranch unsolved for {f}"
        instantiateMVars g
      let v0 ← Elab.Term.elabTerm (← `(0#1)) none
      let v1 ← Elab.Term.elabTerm (← `(1#1)) none
      let pf1 ← runTacticOn (absL.beta #[v1])
      let pf0 ← match idxOp? with
        | none => runTacticOn (absL.beta #[v0])
        | some idxOp =>
          let xOp := xs[idxOp]!
          let t0 := absL.beta #[v0]
          let absOp ← mkLambdaFVars #[xOp] t0
          let mut pfs : Array Expr := #[]
          for k in [:8] do
            let vk ← Elab.Term.elabTerm (← `(($(Syntax.mkNumLit (toString k)) : BitVec 3))) none
            pfs := pfs.push (← runTacticOn (absOp.beta #[vk]))
          pure (mkAppN (mkConst ``bv3_cases) (#[absOp] ++ pfs ++ #[xOp]))
      let pfBody := mkAppN (mkConst ``bv1_cases) #[absL, pf0, pf1, xL]
      let fullTy ← mkForallFVars xs goalTy
      let fullVal ← mkLambdaFVars xs pfBody
      return (fullTy, fullVal)
  liftCoreM <| addDecl (.thmDecl {
    name := lemName, levelParams := [], type := ty, value := val
  })

/-! ## 8 RCW-128 decoders (unreachable when HaveTHExt = false) -/

meta def proveRcwDecoder (f : Name) : Elab.Command.CommandElabM Unit := do
  let lemName := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f
  if (← getEnv).contains lemName then return
  let (ty, val) ← Elab.Command.liftTermElabM do
    let info ← getConstInfo f
    forallTelescope info.type fun xs _ => do
      let app := mkAppN (mkConst f) xs
      let goalTy := mkAppN (mkConst ``OrigS)
        #[mkConst ``OEL0S, mkConst ``OEL0S, mkConst ``OEL0S, mkConst ``Unit, app]
      let g ← mkFreshExprMVar goalTy
      let gs ← Elab.Tactic.run g.mvarId! do
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          unfold $(mkIdent f)
          simp only [bind_assoc, pure_bind, ite_bind_m, ite_true]
          refine origS_bind OEL0S _ _ ?_ (fun _ => ?_)
          · o_prove
          · refine origS_ite_gen _ _ _ (fun _ => ?_) (fun _ => ?_)
            · o_prove
            · refine origS_haveTHExt_bind _ (fun _ => by mr_direct) ?_
              simp only [Bool.not_false, ite_true]
              o_prove)))
      unless gs.isEmpty do throwError "proveRcwDecoder unsolved for {f}"
      let pf ← instantiateMVars g
      let fullTy ← mkForallFVars xs goalTy
      let fullVal ← mkLambdaFVars xs pf
      return (fullTy, fullVal)
  liftCoreM <| addDecl (.thmDecl {
    name := lemName, levelParams := [], type := ty, value := val
  })

#o_soft
/-! ## Re-run `#o_direct` on all MTE + AdvSIMD/PAC decoders + `__DecodeA64_LoadStore` -/
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct in
run_cmd do
  let env ← getEnv
  let order := IsaWitness.Std.Kit.Closure.callOrder env `ArmFull.Functions.__DecodeA64_LoadStore
  let mut advCnt := 0
  for f in order do
    let s := f.toString
    if s.startsWith "ArmFull.Functions.decode_" && (s.splitOn "advsimd").length > 1 && (s.splitOn ".match_").length == 1 then
      if !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f) then
        try
          proveAdvSimdDecoder f
          advCnt := advCnt + 1
        catch e =>
          IO.println s!"advsimd fail {f}: {← e.toMessageData.toString}"
  IO.println s!"advsimd L-split proved: {advCnt}"
  let mut rcwCnt := 0
  for f in order do
    let s := f.toString
    if s.startsWith "ArmFull.Functions.decode_rcw" && (s.splitOn ".match_").length == 1 then
      if !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f) then
        try
          proveRcwDecoder f
          rcwCnt := rcwCnt + 1
        catch e =>
          IO.println s!"rcw fail {f}: {← e.toMessageData.toString}"
  IO.println s!"rcw proved: {rcwCnt}"
  let env ← getEnv
  let todo := order.filter fun f =>
    !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f) &&
    !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenX ++ f) &&
    (let s := f.toString
     s.startsWith "ArmFull.Functions.decode_" ||
     s.startsWith "ArmFull.Functions.__DecodeA64_LoadStore" ||
     s.startsWith "ArmFull.Functions.execute_aarch64_instrs_integer_tags_")
  runDirect todo 0

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
