/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Holds
public import IsaWitness.Release.TwoRun.CalleeSummary.Meta.ReleaseProof
public import IsaWitness.Release.Export.SvebAbiView
public import IsaWitness.Release.Export.UserCallView

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Std IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle
open IsaWitness.Release.Export IsaWitness.Release.Export.UserCallView
set_option autoImplicit false

private theorem read8 (v : View) (p x : VA)
    (h : ∀ i < 8, v.mem (addr p i) = some (Push.Ent.le x i)) :
    Meta.rd64 v p = some x := by
  have e := SvebAbiView.read64_of_bytes x v 0 p (by simpa using h)
  change read64 v p = _
  simpa using e

private theorem read4 (v : View) (p : VA) (x : BitVec 32)
    (h : ∀ i < 4, v.mem (addr p i) = some (Push.Ent.le x i)) :
    IsaWitness.Std.UserView.Abi.readLE v p 4 = some x.toNat := by
  have e := SvebAbiView.readLE_of_bytes x v 4 0 p (by simpa using h)
  simpa using e

private theorem hit (W : VA → Option (BitVec 8)) (p : VA) (n : Nat) (f : Nat → BitVec 8)
    (i : Nat) (hi : i < n) (hn : n ≤ 8) :
    Push.Ent.wr W p n f (addr p i) = some (f i) := by
  have he : (addr p i - p).toNat = i := by
    unfold addr
    bv_omega
  simp only [Push.Ent.wr, he, ite_eq_left hi]

variable {e : Ent} {s t : State} [IsaWitness.ModelIface.Step.StepFacts]

theorem Inv.byteAt {k : Nat} (h : Inv e s k t) (x : VA) (hx : KitMem.Untagged x) :
    (userCallView t).mem x = e.viewAt k x := by
  have hv := h.view x hx
  rw [Step.el0ReadByte_seeReset] at hv
  exact hv

theorem Inv.unchanged (h0 : Inv e s 0 s) (h : Inv e s 30 t)
    (x : VA) (hx : KitMem.Untagged x) (hn : ¬ e.foot x) :
    (userCallView t).mem x = (userCallView s).mem x := by
  rw [h.byteAt x hx, h0.byteAt x hx, e.viewAt_out 30 hn]
  rfl

/-- The two old page fields are the reads at steps 22 and 23, before any stores. -/
theorem entryFields (ok : e.Ok) (h0 : Inv e s 0 s) :
    Meta.rd64 (userCallView s).toView (addr e.pg 24) = some e.head ∧
    IsaWitness.Std.UserView.Abi.readLE (userCallView s).toView (addr e.pg 16) 4 =
      some e.used.toNat := by
  have := ok.pgLo
  constructor
  · apply read8
    intro i hi
    rw [h0.byteAt _ (by unfold KitMem.Untagged addr; bv_omega)]
    exact ok.headR i hi
  · apply read4
    intro i hi
    rw [h0.byteAt _ (by unfold KitMem.Untagged addr; bv_omega)]
    exact ok.usedR i hi

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem stores30 (e : Ent) : e.viewAt 30 =
    Push.Ent.wr (Push.Ent.wr (Push.Ent.wr e.V (addr e.pg 24) 8 (Push.Ent.le e.a))
      e.a 8 (Push.Ent.le e.head)) (addr e.pg 16) 4 (Push.Ent.le (e.used - 1#32)) := rfl

/-- The final reads reflect all three writes, including the head installed before the link. -/
theorem finalFields (ok : e.Ok) (h : Inv e s 30 t) (sep : e.pg.toNat + 32 ≤ e.a.toNat) :
    Meta.rd64 (userCallView t).toView e.a = some e.head ∧
    Meta.rd64 (userCallView t).toView (addr e.pg 24) = some e.a ∧
    IsaWitness.Std.UserView.Abi.readLE (userCallView t).toView (addr e.pg 16) 4 =
      some (e.used.toNat - 1) := by
  have := ok.pgLo
  have := ok.aLo
  refine ⟨read8 _ _ _ ?_, read8 _ _ _ ?_, ?_⟩
  · intro i hi
    rw [h.byteAt _ (by unfold KitMem.Untagged addr; bv_omega), stores30]
    have hn : ¬ (addr e.a i - addr e.pg 16).toNat < 4 := by unfold addr; bv_omega
    rw [Push.Ent.wr, ite_eq_right hn]
    exact hit _ _ _ _ _ hi (by decide)
  · intro i hi
    rw [h.byteAt _ (by unfold KitMem.Untagged addr; bv_omega), stores30]
    have hn : ¬ (addr (addr e.pg 24) i - addr e.pg 16).toNat < 4 := by unfold addr; bv_omega
    have hn' : ¬ (addr (addr e.pg 24) i - e.a).toNat < 8 := by unfold addr; bv_omega
    rw [Push.Ent.wr, ite_eq_right hn, Push.Ent.wr, ite_eq_right hn']
    exact hit _ _ _ _ _ hi (by decide)
  · have eu : (e.used - 1#32).toNat = e.used.toNat - 1 := by
      have := ok.used2
      rw [BitVec.toNat_sub]
      simp
      omega
    rw [← eu]
    apply read4
    intro i hi
    rw [h.byteAt _ (by unfold KitMem.Untagged addr; bv_omega), stores30]
    exact hit _ _ _ _ _ hi (by decide)

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
