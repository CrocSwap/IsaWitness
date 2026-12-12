module
public import IsaWitness.Std.Release.Premises.WalkFold
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Kit.Translate.Internal.Spec
import all IsaWitness.Std.Arch.Memory.Defs.StoreLocal
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak
namespace IsaWitness.Std.Release
set_option autoImplicit false

private theorem lowOnes {a b : Nat} (h : a ≤ b) :
    (2^b - 1) % 2^a = 2^a - 1 := by
  have p := Nat.two_pow_pos a
  have q := Nat.two_pow_pos b
  have l := Nat.mod_lt (2^b - 1) p
  have z : (2^b - 1 + 1) % 2^a = 0 := by
    rw [Nat.sub_add_cancel q]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)
  rw [← Nat.mod_add_mod] at z
  apply Classical.byContradiction
  intro bad
  have less : (2^b - 1) % 2^a + 1 < 2^a := by omega
  rw [Nat.mod_eq_of_lt less] at z
  omega

private theorem in_range (c : Cfg) (acc : Access) (x : BitVec 64)
    (ok : c.vaOutOfRange acc x = false) : c.vaOutOfRange Mem.Store.readAccess x = false := by
  have le : c.addrTop Mem.Store.readAccess ≤ c.addrTop acc := by
    simp only [Cfg.addrTop, Mem.Store.readAccess, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> decide
  unfold Cfg.vaOutOfRange at *
  dsimp only at *
  split
  · rfl
  next h =>
    rw [ite_eq_right (by omega : ¬ c.addrTop acc < c.iaBits)] at ok
    have width : c.addrTop Mem.Store.readAccess + 1 - c.iaBits ≤ c.addrTop acc + 1 - c.iaBits := by omega
    unfold field at *
    rw [← Nat.mod_mod_of_dvd (x.toNat >>> c.iaBits) (Nat.pow_dvd_pow 2 width)]
    cases u : upperHalf x <;> simp [u] at ok ⊢
    · rw [ok, Nat.zero_mod]
    · rw [ok, lowOnes width]

/-- An instruction access may reject a tagged address earlier. If it walks,
the data access walks the same path. No equality of fetch bits is needed. -/
public theorem reads_subset_data (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    {a : Nat} (ha : a ∈ (translate c m acc va).reads) :
    a ∈ (translate c m Mem.Store.readAccess va).reads := by
  have gate (hc : ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true) :
      ¬(c.epd || c.vaOutOfRange Mem.Store.readAccess va || c.e0pd) = true := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, in_range c acc va hc.1.2⟩, hc.2⟩
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, lv, addr, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc] at ha
    cases ha
  · rw [translate_walkErr c m acc va hc hw] at ha
    rw [translate_walkErr c m _ va (gate hc) hw]
    exact ha
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := translate_ok_shape c m acc va hc hw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he'⟩ := translate_ok_shape c m _ va (gate hc) hw
    rw [he] at ha
    rw [he']
    exact ha

public theorem WalkBytesKept.of_visible_writes {s t : State} {va : BitVec 64} {c : Cfg}
    {ws : List (Nat × BitVec 8)} (acc : AccessDescriptor) (cfg : cfgAt s va = some c)
    (dis : DescDisjoint s) (visible : ∀ w ∈ ws, ∃ x, el0ReadPA? s x = some w.1)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem) :
    WalkBytesKept s t va acc c := by
  apply WalkBytesKept.of_fold mem
  intro w hw a ha
  obtain ⟨x, hx⟩ := visible w hw
  exact dis x va c w.1 cfg hx a (reads_subset_data c _ _ va ha)

end IsaWitness.Std.Release
