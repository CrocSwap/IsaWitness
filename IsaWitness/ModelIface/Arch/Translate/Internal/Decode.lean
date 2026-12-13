module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Translate.Internal.Draws

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem bv64_getElem! (d : BitVec 64) (i : Nat) (h : i < 64) : d[i]! = d.getLsbD i := by
  rw [getElem!_pos d i h, BitVec.getLsbD_eq_getElem h]

theorem join1_ofBool (x : Bool) :
    (BitVec.ofBoolListBE (List.map (fun (y : BitVec 1) => y[0]) [BitVec.ofBool x]) : BitVec 1) =
        BitVec.ofBool x := by
  cases x <;> decide

theorem bit_access (d : BitVec 64) (i : Nat) (hi : i < 64) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access d i]) = BitVec.ofBool (d.getLsbD i) :=
        by
  have e := (BitVec.getLsbD_eq_getElem (x := d) (i := i) hi).symm
  simp only [Sail.BitVec.access, Sail.BitVec.join1, bv64_getElem! d i hi, join1_ofBool]
  generalize d.getLsbD i = b
  cases b <;> rfl

/-- The model's descriptor classification for a 64-bit descriptor: invalid without bit 0; with bit 1
a table above
level 3 and a page at level 3; without bit 1 a block where the level allows one. -/
theorem decodeType_ok (d : BitVec 64) (ds : BitVec 1) (tgx : TGx) (level : Int) (s : State) (bo :
    Bool)
    (hb : AArch64_BlockDescSupported 0#1 ds tgx level s = .ok bo s) :
    AArch64_DecodeDescriptorType d 0#1 ds tgx level s =
      .ok (if d.getLsbD 0 = false then DescriptorType.DescriptorType_Invalid
        else if d.getLsbD 1 = true then
          (if level = 3 then DescriptorType.DescriptorType_Leaf else
              DescriptorType.DescriptorType_Table)
        else if bo then DescriptorType.DescriptorType_Leaf else
               DescriptorType.DescriptorType_Invalid) s := by
  unfold AArch64_DecodeDescriptorType
  cases h0 : d.getLsbD 0 <;> cases h1 : d.getLsbD 1
  all_goals have h0' := (BitVec.getLsbD_eq_getElem (x := d) (i := 0) (by omega)).symm.trans h0
  all_goals have h1' := (BitVec.getLsbD_eq_getElem (x := d) (i := 1) (by omega)).symm.trans h1
  all_goals simp [Sail.BitVec.access, Sail.BitVec.join1, bv64_getElem!, join1_ofBool, h0', h1', hb,
              BitVec.length, FINAL_LEVEL, assert, PreSail.assert,
    Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  all_goals done

/-- `DecodeDescriptorType` (64-bit descriptors): `BlockDescSupported` runs only for a block-shaped
  descriptor. -/
theorem decodeType_runs (d : BitVec 64) (ds : BitVec 1) (tgx : TGx) (level : Int) (s0 s : State) (bo
    : Bool)
    (hb : RegsRuns (AArch64_BlockDescSupported 0#1 ds tgx level) s0 (· = bo)) (hs : s.regs =
        s0.regs)
    {P : DescriptorType → State → Prop}
    (hP : ∀ t, Frame s t → P (if d.getLsbD 0 = false then DescriptorType.DescriptorType_Invalid
        else if d.getLsbD 1 = true then
          (if level = 3 then DescriptorType.DescriptorType_Leaf else
              DescriptorType.DescriptorType_Table)
        else if bo then DescriptorType.DescriptorType_Leaf else
               DescriptorType.DescriptorType_Invalid) t) :
    Runs (AArch64_DecodeDescriptorType d 0#1 ds tgx level) s P := by
  obtain ⟨v, t, hr, ht, rfl⟩ := hb s hs
  unfold AArch64_DecodeDescriptorType
  cases h0 : d.getLsbD 0 <;> cases h1 : d.getLsbD 1
  all_goals have h0' := (BitVec.getLsbD_eq_getElem (x := d) (i := 0) (by omega)).symm.trans h0
  all_goals have h1' := (BitVec.getLsbD_eq_getElem (x := d) (i := 1) (by omega)).symm.trans h1
  · exact ⟨_, s, by simp [Sail.BitVec.access, Sail.BitVec.join1, bv64_getElem!, join1_ofBool, h0',
                      h1', BitVec.length,
      FINAL_LEVEL, assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]; rfl,
      by have := hP s (Frame.refl s); simpa only [h0, h1, Bool.false_eq_true, Bool.true_eq_false,
           ite_true, ite_false] using this⟩
  · exact ⟨_, s, by simp [Sail.BitVec.access, Sail.BitVec.join1, bv64_getElem!, join1_ofBool, h0',
                      h1', BitVec.length,
      FINAL_LEVEL, assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]; rfl,
      by have := hP s (Frame.refl s); simpa only [h0, h1, Bool.false_eq_true, Bool.true_eq_false,
           ite_true, ite_false] using this⟩
  · exact ⟨_, t, by
      simp [Sail.BitVec.access, Sail.BitVec.join1, bv64_getElem!, join1_ofBool, h0', h1', hr,
      BitVec.length, FINAL_LEVEL, assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure,
          EStateM.pure]; rfl,
      by have := hP t ht; simpa only [h0, h1, Bool.false_eq_true, Bool.true_eq_false, ite_true,
           ite_false] using this⟩
  · exact ⟨_, s, by simp [Sail.BitVec.access, Sail.BitVec.join1, bv64_getElem!, join1_ofBool, h0',
                      h1', BitVec.length,
      FINAL_LEVEL, assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]; rfl,
      by have := hP s (Frame.refl s); simpa only [h0, h1, Bool.false_eq_true, Bool.true_eq_false,
           ite_true, ite_false] using this⟩
end IsaWitness.Std.Translate.Proof
