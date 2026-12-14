/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.ZeroPhysicalImage
public import IsaWitness.Cycle.Interface.L6MemFetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport

/-!
# L6 Lane L2 (M6 V3ZeroData): `ZeroVisibleImage` (D1043, v10 `Release.Premises.ZeroVisibleImage`)

Transports `ZeroImage` across EL0 translation to `el0ReadPA?`, `el0WritePA?`,
and `el0ReadByte?` when the zeroed physical block is disjoint from page-table descriptors.
-/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.L6.L2
set_option autoImplicit false

/-- Aligned EL0 data read access descriptor for `Translate.translate`. -/
abbrev zeroReadAcc : Access :=
  { fetch := false, read := true, write := false, aligned := true }

private theorem lowOnes {a b : Nat} (h : a ≤ b) : (2 ^ b - 1) % 2 ^ a = 2 ^ a - 1 := by
  have p := Nat.two_pow_pos a
  have q := Nat.two_pow_pos b
  have l := Nat.mod_lt (2 ^ b - 1) p
  have z : (2 ^ b - 1 + 1) % 2 ^ a = 0 := by
    rw [Nat.sub_add_cancel q]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)
  rw [← Nat.mod_add_mod] at z
  apply Classical.byContradiction
  intro bad
  have less : (2 ^ b - 1) % 2 ^ a + 1 < 2 ^ a := by omega
  rw [Nat.mod_eq_of_lt less] at z
  omega

private theorem in_range_readAcc (c : Cfg) (acc : Access) (x : BitVec 64)
    (ok : c.vaOutOfRange acc x = false) : c.vaOutOfRange zeroReadAcc x = false := by
  have le : c.addrTop zeroReadAcc ≤ c.addrTop acc := by
    simp only [Cfg.addrTop, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> decide
  unfold Cfg.vaOutOfRange at *
  dsimp only at *
  split
  · rfl
  next h =>
    have ok1 : if upperHalf x = true then
        field x.toNat (c.addrTop acc) c.iaBits = 2 ^ (c.addrTop acc + 1 - c.iaBits) - 1
      else field x.toNat (c.addrTop acc) c.iaBits = 0 := by
      simpa [show ¬ c.addrTop acc < c.iaBits by omega] using ok
    have width : c.addrTop zeroReadAcc + 1 - c.iaBits ≤ c.addrTop acc + 1 - c.iaBits := by omega
    unfold field at *
    rw [← Nat.mod_mod_of_dvd (x.toNat >>> c.iaBits) (Nat.pow_dvd_pow 2 width)]
    cases u : upperHalf x <;> simp [u] at ok1 ⊢
    · rw [ok1, Nat.zero_mod]
    · rw [ok1, lowOnes width]

private theorem reads_subset_readAcc
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    {a : Nat} (ha : a ∈ (translate c m acc va).reads) :
    a ∈ (translate c m zeroReadAcc va).reads := by
  have gate (hc : ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true) :
      ¬(c.epd || c.vaOutOfRange zeroReadAcc va || c.e0pd) = true := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, in_range_readAcc c acc va hc.1.2⟩, hc.2⟩
  rcases hPW.translate_cases c m acc va with
      hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, lv, addr, d, t, hw⟩
  · rw [hPW.translate_noleaf c m acc va hc] at ha; cases ha
  · rw [hPW.translate_walkErr c m acc va hc hw] at ha
    rw [hPW.translate_walkErr c m _ va (gate hc) hw]; exact ha
  · rw [hPW.translate_reads c m acc va hc] at ha
    rw [hPW.translate_reads c m _ va (gate hc)]; exact ha

private theorem foldl_range_congr (a b : Std.ExtHashMap Nat (BitVec 8))
    (f : Nat → Nat) (g : Nat → BitVec 8) (xs : List Nat) (pa : Nat)
    (h : a.get? pa = b.get? pa) :
    (xs.foldl (fun m i => m.insert (f i) (g i)) a).get? pa =
      (xs.foldl (fun m i => m.insert (f i) (g i)) b).get? pa := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at h ⊢
    split
    · rfl
    · exact h

private theorem applyUpdate_get?_congr (ee : Bool) (a b : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (pa : Nat) (h : a.get? pa = b.get? pa) :
    (applyUpdate ee a u).get? pa = (applyUpdate ee b u).get? pa := by
  cases u with
  | none => exact h
  | some upd =>
    unfold applyUpdate
    exact foldl_range_congr a b (fun i => upd.addr + i)
      (fun i => BitVec.ofNat 8 (upd.new.toNat >>> (8 * if ee then 7 - i else i)))
      (List.range 8) pa h

private theorem translate_eq_of_walk
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {va : BitVec 64} {c : Cfg}
    (hkeep : ∀ a ∈ (translate c (memOf s) zeroReadAcc va).reads,
      ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    (acc : Access) :
    translate c (memOf t) acc va = translate c (memOf s) acc va := by
  apply hPW.readSetLocal
  intro a ha i hi
  have e := hkeep a (reads_subset_readAcc c _ acc va ha) i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e]

theorem zero_visible_pa_and_outside
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} {base : BitVec 56} {n : Nat}
    (z : ZeroImage base n s t)
    (away : ∀ j < n, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) zeroReadAcc va).reads,
        ∀ i < 8, a + i ≠ (base + BitVec.ofNat 56 j).toNat) (x : BitVec 64) :
    el0ReadPA? t x = el0ReadPA? s x ∧
    el0WritePA? t x = el0WritePA? s x ∧
    ((∀ j < n, el0ReadPA? s x ≠ some (base + BitVec.ofNat 56 j).toNat) →
      el0ReadByte? t x = el0ReadByte? s x) := by
  have hcfg : cfgAt t x = cfgAt s x := hFT.cfgAt_regs_only s t x z.2.2.1
  have hwalk : ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) zeroReadAcc x).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i) := by
    intro c hc a ha i hi
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    exact z.2.1 _ (fun j hj => away j hj x c hc a ha i hi)
  cases hc : cfgAt s x with
  | none =>
    simp only [el0ReadPA?, el0WritePA?, el0Write?, el0ReadByte?, hcfg, hc,
      Option.bind_eq_bind, Option.bind_none, Option.map_none, true_and, implies_true]
  | some c =>
    have hrd := translate_eq_of_walk (hwalk c hc) zeroReadAcc
    have hwr := translate_eq_of_walk (hwalk c hc) ⟨false, false, true, true⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [el0ReadPA?, hcfg, hc, Option.bind_eq_bind, Option.bind_some, hrd]
    · simp only [el0WritePA?, el0Write?, hcfg, hc, Option.bind_eq_bind, Option.bind_some, hwr]
    · intro off
      simp only [el0ReadByte?, hcfg, hc, Option.bind_eq_bind, Option.bind_some, hrd]
      cases ht : okResult (translate c (memOf s) zeroReadAcc x) with
      | none => rfl
      | some pu =>
        obtain ⟨pa, u⟩ := pu
        have hpa : el0ReadPA? s x = some pa := by
          simp only [el0ReadPA?, hc, Option.bind_eq_bind, Option.bind_some, ht]; rfl
        have hmem : t.mem.get? pa = s.mem.get? pa := by
          simp only [Std.ExtHashMap.get?_eq_getElem?]
          exact z.2.1 pa (fun j hj e => off j hj (by rw [← e]; exact hpa))
        simp only [Option.bind_some, applyUpdate_get?_congr c.ee t.mem s.mem u pa hmem]

end IsaWitness.Cycle.Proof.L6.L2
