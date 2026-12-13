/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.RepSplit
public import IsaWitness.ModelIface.Arch.Exception.Internal.Head5

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (ESR): the word ReportException writes (repHead_esr) and its equality with the statement
  value (esrWord_eq). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

omit hMF in
/-- The ESR word `ReportException` writes, from the class result `v` (model text). -/
noncomputable def esrWord (rec : ExceptionRecord) (v : Int × BitVec 1) : BitVec 64 :=
  let ec : Int := v.1
  let iss : (BitVec 25) := rec.syndrome
  let iss2 : (BitVec 24) := rec.syndrome2
  let il : (BitVec 1) :=
    if ((((ec == (BitVec.toNat 0x24#8)) || ((ec == (BitVec.toNat 0x25#8)) : Bool)) &&
        ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
               iss 24)])) == 0#1)) : Bool)
    then 1#1
    else v.2
  Mk_ESRType (((((Zeros (n := 8)) +++ iss2) +++ (integer_subrange ec 5 0)) +++ il) +++ iss)

theorem draw_int_regs (n : Nat) (s t : State) (v : Int)
    (h : (do let l ← PreSail.occLabel n; undefined_int_at l () : SailM Int) s = .ok v t) : t.regs =
        s.regs := by
  obtain ⟨w, hw⟩ := undef_pure Undef.int trivial (nextLabel n s) (bumpState n s)
  simp only [Undef.run] at hw
  simp only [bind, EStateM.bind, occLabel_run, hw] at h
  cases h; rfl

theorem draw_bits_regs (n k : Nat) (s t : State) (v : BitVec k)
    (h : (do let l ← PreSail.occLabel n; undefined_bitvector_at l k : SailM (BitVec k)) s = .ok v t)
        : t.regs = s.regs := by
  obtain ⟨w, hw⟩ := undef_pure (Undef.bits k) trivial (nextLabel n s) (bumpState n s)
  simp only [Undef.run] at hw
  simp only [bind, EStateM.bind, occLabel_run, hw] at h
  cases h; rfl

theorem esr_set_vals (el : BitVec 2) (x : BitVec 64) (u t : State) (h : ESR_set el x u = .ok () t) :
    el ≠ 0#2 ∧ t.regs.bank_BitVec_64 (esrOf el) = x := by
  have hc : el = 0#2 ∨ el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := by clear h; revert el; decide
  rcases hc with rfl | rfl | rfl | rfl <;>
  · simp [ESR_set, bind, EStateM.bind, writeReg, PreSail.writeReg, pure, EStateM.pure, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, Unreachable, throw, throwThe, MonadExceptOf.throw,
          EStateM.throw,
      Mk_ESR_EL1_Type, Mk_ESR_EL2_Type, Mk_ESR_EL3_Type, EL0, EL1, EL2, EL3, ArmFull.assert,
          PreSail.assert] at h
    try (cases h; simp [esrOf, RegMap.set])

/-- `repHead`'s ESR write: the class is computed at a state with the entry state's registers. -/
theorem repHead_esr (rec : ExceptionRecord) (el : BitVec 2) (u t : State) (h : repHead rec el u =
    .ok () t) :
    ∃ (v : Int × BitVec 1) (w w' : State), w.regs = u.regs ∧
      AArch64_ExceptionClass rec.exceptype el w = .ok v w' ∧ el ≠ 0#2 ∧
      t.regs.bank_BitVec_64 (esrOf el) = esrWord rec v := by
  simp only [repHead] at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok h
  obtain ⟨_, u2, h2, h⟩ := bind_ok h
  obtain ⟨v, u3, h3, h⟩ := bind_ok h
  obtain ⟨hne, hv⟩ := esr_set_vals el _ u3 t h
  refine ⟨v, u2, u3, (draw_bits_regs _ _ _ _ _ h2).trans (draw_int_regs _ _ _ _ h1), h3, hne, ?_⟩
  rw [hv]; rfl

theorem esrWord_eq (q : EntryQ) (rec : ExceptionRecord) : esrWord rec (q.ec, q.il) = esrValue q rec
    := by
  have hil : ((BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access rec.syndrome 24])) == 0#1) =
      (rec.syndrome.getLsbD 24 == false) := by
    have hb : rec.syndrome[24]! = rec.syndrome.getLsbD 24 := by
      rw [getElem!_pos rec.syndrome 24 (by decide)]; simp [BitVec.getLsbD_eq_getElem]
    simp only [Sail.BitVec.access]; rw [hb]
    cases rec.syndrome.getLsbD 24 <;> decide
  have hs : integer_subrange q.ec 5 0 = BitVec.ofInt 6 q.ec := by
    apply BitVec.eq_of_toNat_eq
    simp [integer_subrange, get_slice_int, Sail.BitVec.castWidth, BitVec.toNat_ofInt,
        Int.toNatChecked]
    omega
  have hz : (Zeros (n := 8)) = 0#8 := by simp [Zeros, Sail.BitVec.castWidth]
  simp only [esrWord, esrValue, Mk_ESRType, hil, hs, hz]
  simp [BitVec.setWidth_eq]
  rfl

end IsaWitness.Std.Exception
