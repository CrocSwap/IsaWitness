/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.WalkDisjoint
public import IsaWitness.Cycle.Proof.User.Translation.FlatMapFrame

@[expose] public noncomputable section

/-! # L3A (M8): `AsyncDesc` — async translation / `DescDisjoint` / `El0PAInjOn` transport -/

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem async_translate [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State}
    (hkeep : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    {va : BitVec 64} {c : Cfg} (cfg : cfgAt s va = some c) (acc : Access) :
    translate c (memOf t) acc va = translate c (memOf s) acc va := by
  apply hPW.readSetLocal
  intro a ha i hi
  have e := hkeep va c cfg a (reads_subset_data c _ acc va ha) i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e]

theorem async_el0WritePA [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} (regs : t.regs = s.regs)
    (hkeep : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    (x : BitVec 64) : el0WritePA? t x = el0WritePA? s x := by
  have same := hFT.cfgAt_regs_only s t x regs
  unfold el0WritePA? el0Write?
  cases cfg : cfgAt s x with
  | none => simp [same, cfg]
  | some c =>
    have wr := async_translate hkeep cfg ⟨false, false, true, true⟩
    simp [same, cfg, wr]

theorem async_inj [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {P : BitVec 64 → Prop} (regs : t.regs = s.regs)
    (hkeep : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    (inj : El0PAInjOn s P) : El0PAInjOn t P := by
  intro va1 va2 pa h1 h2 hp1 hp2
  rw [async_el0WritePA regs hkeep va1] at hp1
  rw [async_el0WritePA regs hkeep va2] at hp2
  exact inj va1 va2 pa h1 h2 hp1 hp2

end IsaWitness.Cycle.Proof.User.Translation
