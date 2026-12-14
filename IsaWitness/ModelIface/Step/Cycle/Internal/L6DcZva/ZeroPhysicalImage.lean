/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Step.Shims

/-! # D369/D1046: exact physical memory image after byte-by-byte DC ZVA zeroing (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Step.S3Zva

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Exact memory image relative to the state after translation. Physical
address addition is the same 56-bit operation as in the model. -/
def ZeroImage (base : BitVec 56) (n : Nat) (s t : State) : Prop :=
  (∀ i < n, t.mem[(base + BitVec.ofNat 56 i).toNat]? = some 0#8) ∧
  (∀ q, (∀ i < n, q ≠ (base + BitVec.ofNat 56 i).toNat) → t.mem[q]? = s.mem[q]?) ∧
  t.regs = s.regs ∧ t.tags = s.tags

theorem ZeroImage.start (base : BitVec 56) (s : State) : ZeroImage base 0 s s :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl, rfl, rfl⟩

theorem ZeroImage.write {base : BitVec 56} {n : Nat} {s u : State}
    (prev : ZeroImage base n s u) {sX : State} (ad : AddressDescriptor)
    (acc : AccessDescriptor) (ok : ZvaByteOKS sX ad.paddress.address)
    (addr : ad.paddress.address = base + BitVec.ofNat 56 n) :
    ∃ st t, PhysMemWrite ad 1 acc none (Zeros (n := 8)) u = .ok st t ∧ IsFault__2 st = false ∧
      ZeroImage base (n + 1) s t := by
  obtain ⟨st, t, hw, hf, mem, hr, _, _, _, ht, _⟩ :=
    Mem.Store.physMemWrite_run ad 1 acc (Zeros (n := 8)) u (by simp) ok.1
  have eq : t.mem = u.mem.insert (base + BitVec.ofNat 56 n).toNat 0#8 := by
    rw [mem, addr]; rfl
  refine ⟨st, t, hw, hf, ?_, ?_, hr.trans prev.2.2.1, ht.trans prev.2.2.2⟩
  · intro i hi
    rw [eq, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · next ne =>
      have hne : i ≠ n := by rintro rfl; simp at ne
      exact prev.1 i (by omega)
  · intro q hq
    have ne := (hq n (by omega)).symm
    rw [eq, Std.ExtHashMap.getElem?_insert, ite_eq_right (by simpa using ne)]
    exact prev.2.1 q (fun i hi => hq i (by omega))

end IsaWitness.Std.Leak
