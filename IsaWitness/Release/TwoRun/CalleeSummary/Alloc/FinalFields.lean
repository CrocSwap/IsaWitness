/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Abi
public import IsaWitness.Release.TwoRun.CalleeSummary.Meta.AllocMeta
public import IsaWitness.Release.Export.SvebAbiView
public import IsaWitness.Release.Export.UserCallView

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Std IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle
open IsaWitness.Release.Export IsaWitness.Release.Export.UserCallView
open Push.Ent (wr le)
set_option autoImplicit false

private theorem hit (W : VA → Option (BitVec 8)) (p : VA) (n : Nat) (f : Nat → BitVec 8)
    (i : Nat) (hi : i < n) (hn : n ≤ 8) : wr W p n f (addr p i) = some (f i) := by
  have he : (addr p i - p).toNat = i := by unfold addr; bv_omega
  simp only [wr, he, ite_eq_left hi]

private theorem lastStores (e : Ent) : e.viewAt 27 =
    wr (wr (wr (e.viewAt 20) (addr e.pg 8) 8 (le e.next))
      (addr e.pg 16) 4 (le (e.used + 1#32)))
      (addr e.base 4) 2 (le (e.size.setWidth 16)) := rfl

variable {e : Ent} {s t : State} [IsaWitness.ModelIface.Step.StepFacts]

theorem Inv.byteAt {k : Nat} (h : Inv e s k t) (x : VA) (hx : KitMem.Untagged x) :
    (userCallView t).mem x = e.viewAt k x := by
  have hv := h.view x hx
  rw [Step.el0ReadByte_seeReset] at hv
  exact hv

theorem Inv.unchanged (h0 : Inv e s 0 s) (h : Inv e s 27 t)
    (x : VA) (hx : KitMem.Untagged x) (hn : ¬ e.foot x) :
    (userCallView t).mem x = (userCallView s).mem x := by
  rw [h.byteAt x hx, h0.byteAt x hx, e.viewAt_out 27 hn]
  rfl

/-- Decode the three post-call memory facts directly from the final register and
byte invariant. The caller supplies the page geometry and count bound. -/
theorem finalFields (ok : e.Ok) (h : Inv e s 27 t) (sep : e.pg.toNat + 20 ≤ e.base.toNat)
    (size : e.size = 40#64) (count : e.used.toNat < 2^32 - 1) :
    (userCallView t).gpr 0 = e.base ∧
    Meta.rd64 (userCallView t).toView (addr e.pg 8) = some e.next ∧
    IsaWitness.Std.UserView.Abi.readLE (userCallView t).toView (addr e.pg 16) 4 =
      some (e.used.toNat + 1) ∧
    IsaWitness.Std.UserView.Abi.readLE (userCallView t).toView (addr e.base 4) 2 = some 40 := by
  have := ok.pgLo
  have := ok.baseLo
  refine ⟨?_, ?_, ?_, ?_⟩
  · change t.regs.gpr[0] = _
    rw [h.gpr, Ent.g27_0]
  · change read64 _ _ = _
    suffices ∀ i < 8, (userCallView t).mem (addr (addr e.pg 8) i) =
        some (le e.next i) by
      simpa using SvebAbiView.read64_of_bytes e.next (userCallView t).toView 0
        (addr e.pg 8) (by simpa using this)
    intro i hi
    rw [h.byteAt _ (by unfold KitMem.Untagged addr; bv_omega), lastStores]
    have hn : ¬ (addr (addr e.pg 8) i - addr e.base 4).toNat < 2 := by unfold addr; bv_omega
    have hn' : ¬ (addr (addr e.pg 8) i - addr e.pg 16).toNat < 4 := by unfold addr; bv_omega
    rw [wr, ite_eq_right hn, wr, ite_eq_right hn']
    exact hit _ _ _ _ _ hi (by decide)
  · have hu : (e.used + 1#32).toNat = e.used.toNat + 1 := by
      rw [BitVec.toNat_add]; simp; omega
    rw [← hu]
    suffices ∀ i < 4, (userCallView t).mem (addr (addr e.pg 16) i) =
        some (le (e.used + 1#32) i) by
      simpa using SvebAbiView.readLE_of_bytes (e.used + 1#32) (userCallView t).toView 4 0
        (addr e.pg 16) (by simpa using this)
    intro i hi
    rw [h.byteAt _ (by unfold KitMem.Untagged addr; bv_omega), lastStores]
    have hn : ¬ (addr (addr e.pg 16) i - addr e.base 4).toNat < 2 := by unfold addr; bv_omega
    rw [wr, ite_eq_right hn]
    exact hit _ _ _ _ _ hi (by decide)
  · suffices ∀ i < 2, (userCallView t).mem (addr (addr e.base 4) i) =
        some (le 40#16 i) by
      simpa using SvebAbiView.readLE_of_bytes 40#16 (userCallView t).toView 2 0
        (addr e.base 4) (by simpa using this)
    intro i hi
    rw [h.byteAt _ (by unfold KitMem.Untagged addr; bv_omega), lastStores, size]
    exact hit _ _ _ _ _ hi (by decide)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
