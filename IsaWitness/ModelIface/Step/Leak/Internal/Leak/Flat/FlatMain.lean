/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatRead
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatWrite
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatMon
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak.FlatLE

namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem ofNat_add_toNat (va : BitVec 64) (i : Nat) :
    BitVec.ofNat 64 (va.toNat + i) = va + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem byte_eq {n : Nat} (w : BitVec (n * 8)) (i : Nat) :
    (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8 = BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_cast, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    show (2 : Nat) ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]

private theorem accVAs_mem {va' : Nat} {va : BitVec 64} {n : Nat}
    (h : va' ∈ (List.range n).map (va.toNat + ·)) : ∃ i < n, va' = va.toNat + i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- The read shape: visibility and the flat value from `read_flat`. -/
private theorem read_shape {s : State} {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (hbytes : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8)) :
    (∀ va' ∈ (List.range n).map (va.toNat + ·), ∃ b, RealByte s va' b) ∧
    ∀ f : Nat → BitVec 8, (∀ va' ∈ (List.range n).map (va.toNat + ·), RealByte s va' (f va')) →
      v.toNat = leVal f va.toNat n := by
  refine ⟨fun va' h => ?_, fun f hf => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := accVAs_mem h
    exact ⟨_, by unfold RealByte; rw [ofNat_add_toNat]; exact hbytes i hi⟩
  · apply FlatLE.toNat_eq_leVal v f va.toNat
    intro i hi
    have h1 := hf (va.toNat + i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    unfold RealByte at h1
    rw [ofNat_add_toNat, hbytes i hi] at h1
    exact Option.some.inj h1

/-- The write shape: the written bytes show the flat store. -/
private theorem write_shape {t : State} {va : BitVec 64} {n : Nat} {w : BitVec (n * 8)}
    (f : Nat → BitVec 8)
    (hbytes : ∀ i < n, el0ReadByte? t (va + BitVec.ofNat 64 i) =
      some ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) :
    ∀ va' ∈ (List.range n).map (va.toNat + ·), RealByte t va' (leStore f va.toNat n w.toNat va') :=
      by
  intro va' h
  obtain ⟨i, hi, rfl⟩ := accVAs_mem h
  unfold RealByte leStore
  rw [ofNat_add_toNat, hbytes i hi, if_pos (by omega), byte_eq,
      show va.toNat + i - va.toNat = i by omega]

public section

/-- A data call of `MemV1` (not an exclusive monitor). -/
def MemV1Data : {α : Type} → Mem.Call α → Prop
  | _, .read .. => True
  | _, .readP .. => True
  | _, .write .. => True
  | _, .writeP .. => True
  | _, .writePO .. => True
  | _, _ => False

/-- **A27, data calls.** `MemCallFlatV1` for the plain and pair reads and writes. -/
theorem memCallFlatV1_data {α : Type} (c : Mem.Call α) (hc : MemV1 c) (hd : MemV1Data c)
    (s t : State) (v : α)
    (hready : MemCallReady c s) (hinj : El0PAInjOn s (fun va => va.toNat ∈ accVAs true c))
    (hdis : DescDisjoint s) (hrun : c.run s = .ok v t) :
    (∀ va ∈ accVAs false c, ∃ b, RealByte s va b) ∧
    ∀ f : Nat → BitVec 8, (∀ va ∈ accVAs false c, RealByte s va (f va)) →
      ∃ f', FlatStep c f v f' ∧ (∀ va ∈ accVAs true c, RealByte t va (f' va)) ∧
        (∀ va : BitVec 64, va.getLsbD 55 = false → (∀ x ∈ accVAs true c, va.toNat % 2 ^ 56 ≠ x % 2
                                                    ^ 56) →
          el0ReadByte? t va = el0ReadByte? s va) := by
  cases c with
  | read va n acc =>
    have hR := FlatRead.read_flat (v := v) hready hdis (Or.inr ⟨rfl, hrun⟩)
    have hA : accVAs false (Mem.Call.read va n acc) = (List.range n).map (va.toNat + ·) := by
      simp [accVAs, memAccs]
    have hB : accVAs true (Mem.Call.read va n acc) = [] := by simp [accVAs, memAccs]
    obtain ⟨hvis, hval⟩ := read_shape hR.1
    rw [hA, hB]
    exact ⟨hvis, fun f hf => ⟨f, ⟨hval f hf, rfl⟩, by simp, fun x hx _ => hR.2 x hx⟩⟩
  | readP va n acc pair =>
    have hR := FlatRead.read_flat (v := v) hready hdis (Or.inl hrun)
    have hA : accVAs false (Mem.Call.readP va n acc pair) = (List.range n).map (va.toNat + ·) := by
      simp [accVAs, memAccs]
    have hB : accVAs true (Mem.Call.readP va n acc pair) = [] := by simp [accVAs, memAccs]
    obtain ⟨hvis, hval⟩ := read_shape hR.1
    rw [hA, hB]
    exact ⟨hvis, fun f hf => ⟨f, ⟨hval f hf, rfl⟩, by simp, fun x hx _ => hR.2 x hx⟩⟩
  | write va n acc w =>
    have hB : accVAs true (Mem.Call.write va n acc w) = (List.range n).map (va.toNat + ·) := by
      simp [accVAs, memAccs]
    have hA : accVAs false (Mem.Call.write va n acc w) = [] := by simp [accVAs, memAccs]
    rw [hB] at hinj
    have hW := FlatWrite.write_flat hready hinj hdis (Or.inr (Or.inr ⟨rfl, rfl, hrun⟩))
    rw [hA, hB]
    exact ⟨by simp, fun f _ => ⟨_, rfl, write_shape f hW.1, hW.2⟩⟩
  | writeP va n acc pair w =>
    have hB : accVAs true (Mem.Call.writeP va n acc pair w) = (List.range n).map (va.toNat + ·) :=
      by
      simp [accVAs, memAccs]
    have hA : accVAs false (Mem.Call.writeP va n acc pair w) = [] := by simp [accVAs, memAccs]
    rw [hB] at hinj
    have hW := FlatWrite.write_flat hready hinj hdis (Or.inr (Or.inl ⟨rfl, hrun⟩))
    rw [hA, hB]
    exact ⟨by simp, fun f _ => ⟨_, rfl, write_shape f hW.1, hW.2⟩⟩
  | writePO va n acc pair hi w =>
    have hB : accVAs true (Mem.Call.writePO va n acc pair hi w) = (List.range n).map (va.toNat + ·)
        :=
      by
      simp [accVAs, memAccs]
    have hA : accVAs false (Mem.Call.writePO va n acc pair hi w) = [] := by simp [accVAs, memAccs]
    rw [hB] at hinj
    have hW := FlatWrite.write_flat hready hinj hdis (Or.inl hrun)
    rw [hA, hB]
    exact ⟨by simp, fun f _ => ⟨_, rfl, write_shape f hW.1, hW.2⟩⟩
  | _ => exact hd.elim

/-- **A27 `MemCallFlatV1`**, all seven covered calls. -/
theorem memCallFlatV1 : MemCallFlatV1 := by
  intro α c hc s t v hready hinj hdis hrun
  cases c with
  | read va n acc => exact memCallFlatV1_data _ hc trivial s t v hready hinj hdis hrun
  | readP va n acc pair => exact memCallFlatV1_data _ hc trivial s t v hready hinj hdis hrun
  | write va n acc w => exact memCallFlatV1_data _ hc trivial s t v hready hinj hdis hrun
  | writeP va n acc pair w => exact memCallFlatV1_data _ hc trivial s t v hready hinj hdis hrun
  | writePO va n acc pair hi w => exact memCallFlatV1_data _ hc trivial s t v hready hinj hdis hrun
  | setExclusive va sz =>
    cases v
    have hA : ∀ w, accVAs w (Mem.Call.setExclusive va sz) = [] := by intro w; simp [accVAs, memAccs]
    rw [hA, hA]
    exact ⟨by simp, fun f _ => ⟨f, rfl, by simp,
                                fun y hy _ => FlatMon.setExclusive_flat hready hdis hrun y hy⟩⟩
  | exclusivePass va sz =>
    have hA : ∀ w, accVAs w (Mem.Call.exclusivePass va sz) = [] := by intro w; simp
        [accVAs, memAccs]
    rw [hA, hA]
    exact ⟨by simp, fun f _ => ⟨f, rfl, by simp,
                                fun y hy _ => FlatMon.exclusivePass_flat hready hdis hrun y hy⟩⟩
  | _ => exact hc.elim

end

end IsaWitness.Std.Leak
