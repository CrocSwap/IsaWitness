/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.PostBytes

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Std IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle
open IsaWitness.Release.Export IsaWitness.Release.Export.UserCallView
open Meta
set_option autoImplicit false

/-- The return site avoids both traces for every load base, even modulo 64 bits. -/
theorem outside (b : VA) : ¬ (summary b).Region (b + 0x1de518#64) := by
  rintro ⟨k, hk, he⟩
  have h : (0x1de518#64) = pcOf (idx k) := by
    change b + 0x1de518#64 = b + pcOf (idx k) at he
    bv_omega
  have ne : ∀ i : Fin 30, 0x1de518#64 ≠ pcOf (idx i.val) := by decide +kernel
  exact ne ⟨k, hk⟩ h

/-- Membership in this page implies that the object follows the page header. -/
theorem page_before {q : PageS} {v : View} {a : VA}
    (h : PageMeta v q.g q.free q.loc q.alloc) (ha : a ∈ q.alloc) :
    q.g.base.toNat + 32 ≤ a.toNat := by
  obtain ⟨-, -, -, start, last, -, -, perm, -⟩ := h
  have hb := perm.mem_iff.mp (List.mem_append_right _ ha)
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hb
  rw [← e, PageG.block, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hm := Nat.mul_le_mul_right q.g.bsize (Nat.le_of_lt (List.mem_range.mp hi))
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Interpret the machine return as a push to the local chain. The protected read set is
an entry-only layout obligation, with no condition on the returned memory. -/
theorem released [IsaWitness.ModelIface.Step.StepFacts]
    {s t : State} {lo m : VA} {n : Nat} {q : PageS} {qs : List PageS}
    {live : List (VA × Nat)} {e : Ent}
    (ok : e.Ok) (h0 : Inv e s 0 s) (hf : Inv e s 30 t)
    (hm : AllocMeta (userCallView s).toView lo n m (userCallView s).tpidr (q :: qs) live)
    (pg : q.g.base = e.pg) (ha : e.a ∈ q.alloc)
    (sep : ∀ x, retained (userCallView s).toView lo n m (userCallView s).tpidr q qs x →
      KitMem.Untagged x ∧ ¬ e.foot x) :
    AllocMeta (userCallView t).toView lo n m (userCallView t).tpidr
      (q.release e.a :: qs) (live.filter (fun b => b.1 != e.a)) ∧
    ∀ x, privMeta (userCallView t).toView lo n m (userCallView t).tpidr
        (q.release e.a :: qs) x →
      privMeta (userCallView s).toView lo n m (userCallView s).tpidr (q :: qs) x ∨
      q.g.InBlockAt e.a x := by
  have page := hm.2.2.2.1 q (by simp)
  have before := page_before page ha
  rw [pg] at before
  obtain ⟨old, count⟩ := entryFields ok h0
  obtain ⟨link, head, used⟩ := finalFields ok hf before
  rw [← pg] at old count head used
  have len := Option.some.inj (count.symm.trans page.2.2.2.2.2.2.2.2)
  rw [len] at used
  have tls : (userCallView t).tpidr = (userCallView s).tpidr := hf.tls.trans h0.tls.symm
  rw [tls]
  exact hm.release ha (by intro h; rw [h] at before; simp at before)
    (fun x hx => Inv.unchanged h0 hf x (sep x hx).1 (sep x hx).2) old link head used

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
