/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.Entry
public import IsaWitness.Release.Export.TwoRunRegAgree


@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Release.Export
namespace IsaWitness.Release.Function.IsCanonical.Tail
open IsaWitness.Release.Function.IsCanonical.Card
open IsaWitness.Release.TwoRun.CalleeSummary
set_option autoImplicit false

theorem initial {real : Type} [SailReal real] [SailReal.Laws real]
    (e : Ent) (hok : e.Ok) (s : State) {R : MapRef}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (hC : CardInv (real := real) R e.b imgs s) (hi : (entry, codeLen, img) ∈ imgs)
    (hg : s.regs.gpr = e.g0) (hs : s.regs.SP_EL0 = e.sp)
    (hv : ∀ x, KitMem.Untagged x → el0ReadByte? (seeReset s) x = e.V x)
    (hr : ∀ i < 64, (el0ReadPA? (seeReset s) (e.sp + BitVec.ofNat 64 i)).isSome) :
    Inv e s 0 s := by
  obtain ⟨-, -, -, -, code, sep, -, -, -, nl⟩ := hC
  have hc := code (entry, codeLen, img) hi
  refine ⟨hg, hs, TwoRunRegAgree.agree_refl _ _, hv, hc, sep, by simp [Ent.stores],
    by simp [Ent.stores], ?_, fun _ => rfl, fun h => absurd h (by decide), fun _ _ _ => rfl⟩
  intro r h i hi
  simp only [Ent.loads, List.mem_singleton] at h
  subst r
  apply nl _ _ (hr i hi)
  apply KitMem.Untagged.of_lt
  have := hok.spLo
  change i < 64 at hi
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end IsaWitness.Release.Function.IsCanonical.Tail
