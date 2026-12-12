module
public import IsaWitness.Std.Cycle.Proof.ZeroPhysicalImage
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicOldBytes
public import IsaWitness.Std.Release.Premises.AsyncDesc
public import IsaWitness.Std.Release.Premises.AsyncReadOutside
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Kit.Translate.Internal.View
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section


theorem zero_visible_image {s t : State} {base : BitVec 56} {n : Nat}
    (z : ZeroImage base n s t) (dis : DescDisjoint s)
    (away : ∀ j < n, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) Mem.Store.readAccess va).reads,
        ∀ i < 8, a + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    DescDisjoint t ∧ ∀ x, el0ReadPA? t x = el0ReadPA? s x ∧ el0WritePA? t x = el0WritePA? s x ∧
      (∀ j < n, el0ReadPA? s x = some (base + BitVec.ofNat 56 j).toNat →
        isMMIO (base + BitVec.ofNat 56 j).toNat = false → el0ReadByte? t x = some 0#8) ∧
      ((∀ j < n, el0ReadPA? s x ≠ some (base + BitVec.ofNat 56 j).toNat) →
        el0ReadByte? t x = el0ReadByte? s x) := by
  have walk : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) Mem.Store.readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i) := by
    intro va c cfg a ha i hi
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    exact z.2.1 _ (fun j hj => away j hj va c cfg a ha i hi)
  have next := async_desc walk z.2.2.1 dis
  refine ⟨next, fun x => ?_⟩
  obtain ⟨r,w⟩ := async_pa walk z.2.2.1 x
  refine ⟨r,w,?_,?_⟩
  · intro j hj p ram
    rw [el0ReadByte_of_pa next (r.trans p) ram, Std.ExtHashMap.get?_eq_getElem?]
    exact z.1 j hj
  · intro off
    apply async_read_local x (cfgAt_regs_only s t x z.2.2.1) (walk x)
    intro pa hp
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    exact z.2.1 _ (fun j hj e => off j hj (by rw [← e]; exact hp))

end
end IsaWitness.Std.Release
