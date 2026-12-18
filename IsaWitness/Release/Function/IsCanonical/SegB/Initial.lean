/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.Entry
public import IsaWitness.Release.Export.TwoRunRegAgree

/-! Recover the trace invariant at the allocator return using the card map and the block. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Release.Export
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Function.IsCanonical.Card
open IsaWitness.Release.TwoRun.CalleeSummary
set_option autoImplicit false

private theorem rangeLow {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 55) :
    LowRange a n := by
  intro j hj
  apply KitMem.Untagged.of_lt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem storesLow (e : Ent) (hok : e.Ok) : ∀ r ∈ e.stores, LowRange r.1 r.2 := by
  have := hok.blkLo
  intro r hr
  apply rangeLow
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem loadsLow (e : Ent) (hok : e.Ok) : ∀ r ∈ e.loads, LowRange r.1 r.2 := by
  intro r hr
  apply rangeLow
  simp only [Ent.loads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have := hok.blkLo
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have h := hok.hl
    unfold KitPie.LowImage hiGot at h
    have he : e.gotA.toNat = e.b.toNat + 0x45ae90 :=
      KitPie.atB_toNat (a := 0x45ae90#64) hok.hl (by decide)
    change e.gotA.toNat + 8 ≤ _
    rw [he]
    omega
  · exact hok.gLo

theorem initial {real : Type} [SailReal real] [SailReal.Laws real]
    (e : Ent) (hok : e.Ok) (s : State) {R : MapRef}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (hC : CardInv (real := real) R e.b imgs s) (hi : (entry, codeLen, img) ∈ imgs)
    (hg : s.regs.gpr = e.g0) (hs : s.regs.SP_EL0 = e.sp)
    (hv : ∀ x, KitMem.Untagged x → el0ReadByte? (seeReset s) x = e.V x)
    (hw : ∀ r ∈ e.stores, WritableRange (seeReset s) r.1 r.2)
    (hr : ∀ r ∈ e.loads ++ e.stores, ∀ i < r.2,
      (el0ReadPA? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome) :
    Inv e s 0 s := by
  obtain ⟨-, -, -, -, code, sep, -, -, wna, nl⟩ := hC
  have hc := code (entry, codeLen, img) hi
  refine ⟨hg, hs, TwoRunRegAgree.agree_refl _ _, hv, hc, sep,
    fun r h => wna _ _ (storesLow e hok r h) (hw r h), hw, ?_, fun _ => rfl,
    fun _ _ _ => rfl⟩
  intro r h i hlt
  apply nl _ _ (hr r h i hlt)
  exact (List.mem_append.mp h).elim (fun hl => loadsLow e hok r hl i hlt)
    (fun hs => storesLow e hok r hs i hlt)

end IsaWitness.Release.Function.IsCanonical.SegB
