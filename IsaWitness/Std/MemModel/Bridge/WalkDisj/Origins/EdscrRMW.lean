/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenRulesS
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.RegsSame

@[expose] public noncomputable section
/-!
# EDSCR read-modify-write keeps `EDSCR.HDE`

`OriginRegsEq` freezes `EDSCR.HDE` (`edscr_hde`), so a lemma for `EDSCR_write v` with `v` arbitrary
cannot keep `OEL0`. Every write of the cycle is a read-modify-write
`EDSCR_write (_update_EDSCR_Type_X (EDSCR_read ()) x)` of a field other than `HDE`, which keeps it.

`origS_edscr_rmw` is the rule for `EDSCR_read () >>= fun w => EDSCR_write (f w)` (and with a
continuation, and with a step `q` that keeps the registers between the read and the write), given
`HDE (f w) = HDE w`. `hde_update_*` give that for each field updater.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-! ## Bit facts -/

/-- An update of bits `[lo, lo + n)` away from bit 14 keeps `HDE`. -/
theorem hde_updateSubrange' (v : BitVec 32) (lo n : Nat) (y : BitVec n)
    (h : lo + n ≤ 14 ∨ 15 ≤ lo) :
    _get_EDSCR_Type_HDE (Sail.BitVec.updateSubrange' v lo n y) = _get_EDSCR_Type_HDE v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp only [_get_EDSCR_Type_HDE, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hl : 14 < lo
  · simp [hl]
  · have ho : ¬14 - lo < n := by omega
    simp [hl, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ 14 - lo)]

theorem hde_updateSubrange (v : BitVec 32) (hi lo : Nat) (y : BitVec (hi - lo + 1))
    (h : hi < 14 ∨ 15 ≤ lo) (hle : lo ≤ hi) :
    _get_EDSCR_Type_HDE (Sail.BitVec.updateSubrange v hi lo y) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange' v lo _ y (by omega)

theorem hde_update_PipeAdv (v : BitVec 32) (x : BitVec 1) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv v x) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange v 25 25 x (by omega) (by omega)
theorem hde_update_ITE (v : BitVec 32) (x : BitVec 1) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_ITE v x) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange v 24 24 x (by omega) (by omega)
theorem hde_update_ITO (v : BitVec 32) (x : BitVec 1) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_ITO v x) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange v 28 28 x (by omega) (by omega)
theorem hde_update_SDD (v : BitVec 32) (x : BitVec 1) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_SDD v x) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange v 16 16 x (by omega) (by omega)
theorem hde_update_MA (v : BitVec 32) (x : BitVec 1) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_MA v x) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange v 20 20 x (by omega) (by omega)
theorem hde_update_STATUS (v : BitVec 32) (x : BitVec 6) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_STATUS v x) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange v 5 0 x (by omega) (by omega)
theorem hde_update_ERR (v : BitVec 32) (x : BitVec 1) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_ERR v x) = _get_EDSCR_Type_HDE v :=
  hde_updateSubrange v 6 6 x (by omega) (by omega)

/-! ## `EDSCR_read` and the value-carrying predicate -/

/-- The value `EDSCR_read ()` returns in `u`. -/
def edscrRd (u : St) : BitVec 32 :=
  Sail.BitVec.updateSubrange (Register._EDSCR.get u.regs) 30 29
    (BitVec.slice (Register.MDCCSR_EL0.get u.regs) 29 2)

theorem edscr_read_run (u : St) : (EDSCR_read () : M (BitVec 32)) u = .ok (edscrRd u) u := rfl

theorem hde_edscrRd (u : St) :
    _get_EDSCR_Type_HDE (edscrRd u) = _get_EDSCR_Type_HDE (Register._EDSCR.get u.regs) :=
  hde_updateSubrange _ 30 29 _ (by omega) (by omega)

/-- A step whose result is a function of the state it starts in, run from that state: an `OrigS`
lemma for each value of the result gives one for the step. -/
theorem origS_read_dep {E A B : OPred} {α β : Type} (p : M β) (rd : St → α) (g : α → M β)
    (hp : ∀ u, p u = g (rd u) u) (hmr : MemReify p)
    (hg : ∀ a, OrigS E (fun s m u => A s m u ∧ rd u = a) B (g a)) : OrigS E A B p := by
  refine ⟨⟨hmr, fun s m u hu hside => ?_⟩, fun s m u hu hside => ?_⟩
  · rw [hp u] at hside ⊢
    exact (hg (rd u)).1.2 s m u ⟨hu, rfl⟩ hside
  · rw [hp u] at hside ⊢
    exact (hg (rd u)).2 s m u ⟨hu, rfl⟩ hside

/-- `OEL0S` and the `EDSCR.HDE` of `w` is the live one. -/
def OEL0SW (w : BitVec 32) : OPred := fun s m u =>
  OEL0S s m u ∧ _get_EDSCR_Type_HDE w = _get_EDSCR_Type_HDE (Register._EDSCR.get u.regs)

/-! ## `EDSCR_write` from `OEL0SW w` back to `OEL0S` -/

theorem oel0_edscr_set {s u : State} {m : Mem} (v : BitVec 32) (h : OEL0 s m u)
    (hv : _get_EDSCR_Type_HDE v = _get_EDSCR_Type_HDE (Register._EDSCR.get u.regs)) :
    OEL0 s m { u with regs := Register._EDSCR.set v u.regs } := by
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := h
  refine ⟨hctrl, hdis, ?_, hinv⟩
  have hn : inOriginBank32 Bank_BitVec_32._EDSCR = false := by decide
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := hregs.b64, b128 := hregs.b128
    b32 := fun k' hk' => by
      have hne' : k' ≠ Bank_BitVec_32._EDSCR := fun heq => by subst heq; rw [hn] at hk'; cases hk'
      simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set_ne _ _ hne'] using hregs.b32 k' hk'
    b2 := hregs.b2, bInt := hregs.bInt, bBool := hregs.bBool, bSignal := hregs.bSignal
    edscr_hde := by
      have h1 := hregs.edscr_hde
      simp only [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set_same] at h1 hv ⊢
      rw [hv]; exact h1
  }

/-- `EDSCR_write v` when `HDE v` is the `HDE` of `w` and `w`'s is the live one. -/
theorem origS_edscr_write {E : OPred} (w v : BitVec 32)
    (hv : _get_EDSCR_Type_HDE v = _get_EDSCR_Type_HDE w) :
    OrigS E (OEL0SW w) OEL0S (EDSCR_write v : M Unit) := by
  unfold EDSCR_write
  refine origS_bind (fun s m u => OEL0SW w s m u) _ _ (origS_readReg _ ?_) (fun x => ?_)
  · intro s m u t h hr
    refine ⟨⟨h.1.1, ors_EE s m u t h.1.2 hr⟩, ?_⟩
    rw [h.2, hr]
  · refine origS_bind (fun s m u => OEL0SW w s m u) _ _ (origS_writeReg _ _ ?_ ?_) (fun _ => ?_)
    · intro s m u h
      refine ⟨⟨h.1.1, (ows_EE_b64 .MDCCSR_EL0 _ (by decide)).1 s m u h.1.2⟩, ?_⟩
      rw [h.2]; rfl
    · intro u hu; exact hu
    · refine origS_writeReg _ _ ?_ ?_
      · intro s m u h
        exact ⟨h.1.1, oel0_edscr_set v h.1.2 (hv.trans h.2)⟩
      · intro u hu; exact hu

/-! ## The read-modify-write rules -/

theorem origS_edscr_rmw {E : OPred} (f : BitVec 32 → BitVec 32)
    (hf : ∀ w, _get_EDSCR_Type_HDE (f w) = _get_EDSCR_Type_HDE w)
    (hmr : MemReify (EDSCR_read () >>= fun w => (EDSCR_write (f w) : M Unit))) :
    OrigS E OEL0S OEL0S (EDSCR_read () >>= fun w => (EDSCR_write (f w) : M Unit)) := by
  refine origS_read_dep _ edscrRd (fun w => (EDSCR_write (f w) : M Unit))
    (fun u => by rw [bind_ok (edscr_read_run u)]) hmr (fun a => ?_)
  refine origS_weaken _ (origS_edscr_write a (f a) (hf a)) ?_ (oimp_refl _)
  intro s m u ⟨hu, ha⟩
  exact ⟨hu, ha ▸ hde_edscrRd u⟩

theorem origS_edscr_rmw_k {E B : OPred} {β : Type} (f : BitVec 32 → BitVec 32)
    (hf : ∀ w, _get_EDSCR_Type_HDE (f w) = _get_EDSCR_Type_HDE w) (k : Unit → M β)
    (hmr : MemReify (EDSCR_read () >>= fun w => (EDSCR_write (f w) : M Unit) >>= k))
    (hk : ∀ x, OrigS E OEL0S B (k x)) :
    OrigS E OEL0S B (EDSCR_read () >>= fun w => (EDSCR_write (f w) : M Unit) >>= k) := by
  refine origS_read_dep _ edscrRd (fun w => (EDSCR_write (f w) : M Unit) >>= k)
    (fun u => by rw [bind_ok (edscr_read_run u)]) hmr (fun a => ?_)
  refine origS_bind OEL0S _ _
    (origS_weaken _ (origS_edscr_write a (f a) (hf a)) ?_ (oimp_refl _)) hk
  intro s m u ⟨hu, ha⟩
  exact ⟨hu, ha ▸ hde_edscrRd u⟩

/-- A step that keeps the registers keeps `OEL0SW a` from a state whose `EDSCR_read` is `a`. -/
theorem origS_keepW {E : OPred} {γ : Type} (q : M γ) (hq : OrigS E OEL0S OEL0S q)
    (hqr : RegsSame q) (a : BitVec 32) :
    OrigS E (fun s m u => OEL0S s m u ∧ edscrRd u = a) (OEL0SW a) q := by
  refine ⟨⟨hq.1.1, fun s m u hu hside => ?_⟩, fun s m u hu hside => hq.2 s m u hu.1 hside⟩
  obtain ⟨h1, h2, h3⟩ := hq.1.2 s m u hu.1 hside
  refine ⟨h1, fun b t ht => ⟨h2 b t ht, ?_⟩, h3⟩
  rw [rs_ok hqr ht, ← hu.2]; exact hde_edscrRd u

/-- With a step `q` between the read and the write that keeps the registers. -/
theorem origS_edscr_rmw_mid {E : OPred} {γ : Type} (q : M γ) (hq : OrigS E OEL0S OEL0S q)
    (hqr : RegsSame q) (f : BitVec 32 → γ → BitVec 32)
    (hf : ∀ w x, _get_EDSCR_Type_HDE (f w x) = _get_EDSCR_Type_HDE w)
    (hmr : MemReify (EDSCR_read () >>= fun w => q >>= fun x => (EDSCR_write (f w x) : M Unit))) :
    OrigS E OEL0S OEL0S
      (EDSCR_read () >>= fun w => q >>= fun x => (EDSCR_write (f w x) : M Unit)) := by
  refine origS_read_dep _ edscrRd (fun w => q >>= fun x => (EDSCR_write (f w x) : M Unit))
    (fun u => by rw [bind_ok (edscr_read_run u)]) hmr (fun a => ?_)
  exact origS_bind (OEL0SW a) _ _ (origS_keepW q hq hqr a)
    (fun x => origS_edscr_write a (f a x) (hf a x))

/-- With a step `q` between the read and the write, and a continuation `k` after the write. -/
theorem origS_edscr_rmw_mid_k {E B : OPred} {γ β : Type} (q : M γ) (hq : OrigS E OEL0S OEL0S q)
    (hqr : RegsSame q) (f : BitVec 32 → γ → BitVec 32)
    (hf : ∀ w x, _get_EDSCR_Type_HDE (f w x) = _get_EDSCR_Type_HDE w) (k : Unit → M β)
    (hmr : MemReify
      (EDSCR_read () >>= fun w => q >>= fun x => (EDSCR_write (f w x) : M Unit) >>= k))
    (hk : ∀ x, OrigS E OEL0S B (k x)) :
    OrigS E OEL0S B
      (EDSCR_read () >>= fun w => q >>= fun x => (EDSCR_write (f w x) : M Unit) >>= k) := by
  refine origS_read_dep _ edscrRd (fun w => q >>= fun x => (EDSCR_write (f w x) : M Unit) >>= k)
    (fun u => by rw [bind_ok (edscr_read_run u)]) hmr (fun a => ?_)
  exact origS_bind (OEL0SW a) _ _ (origS_keepW q hq hqr a)
    (fun x => origS_bind OEL0S _ _ (origS_edscr_write a (f a x) (hf a x)) hk)

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
