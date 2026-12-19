/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ZeroImageCondition
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof

/-!
# User Lane L2 (M6 V3ZeroData): `ZeroPhysicalImage` (D1043, v10 `Cycle.Proof.ZeroPhysicalImage`)

Exact physical memory zero-block image relative to the post-translation state,
using 56-bit physical address addition and `ArchFacts.Memory.Internal.StoreProof.Facts`.
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.S3Zva
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

theorem ZeroImage.start (base : BitVec 56) (s : State) : ZeroImage base 0 s s :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl, rfl, rfl⟩

theorem ZeroImage.write
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    {base : BitVec 56} {n : Nat} {s u : State}
    (prev : ZeroImage base n s u) {sX : State} (ad : AddressDescriptor)
    (acc : AccessDescriptor) (ok : ZvaByteOKS sX ad.paddress.address)
    (addr : ad.paddress.address = base + BitVec.ofNat 56 n) :
    ∃ st t, PhysMemWrite ad 1 acc none (0#8) u = .ok st t ∧ IsFault__2 st = false ∧
      ZeroImage base (n + 1) s t := by
  obtain ⟨st, t, hw, hf, mem, hr, _, _, _, ht, _⟩ :=
    hSP.physMemWrite_run ad 1 acc (0#8) u (by simp) ok.1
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

end IsaWitness.Cycle.Proof.User.Effects
