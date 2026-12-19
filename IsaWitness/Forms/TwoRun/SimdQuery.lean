/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SimdView
public import IsaWitness.Forms.TwoRun.SAluShift

public section
namespace IsaWitness.Forms.TwoRun.Simd
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl SimdAccess
open IsaWitness.Std (Prog State)
set_option autoImplicit false
section
variable {v : View} {P : Prog → Prop} (C : PathClosed v P)
include C
theorem PathClosed.bumps (ks : List Nat) {p : Prog} (h : P p) :
    P (BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact h
  | cons _ _ ih => exact C.bump ih

theorem el2Path {k : Bool → Prog} (hk : P (k v.active)) :
    P (askEL2 k) := by
  unfold View.active at hk
  refine C.test View.el2 (fun e => ?_) (fun e => ?_)
  · refine C.test View.el3 (fun a => C.bump ?_) (fun a => ?_)
    · refine C.test View.ns (fun n => ?_) (fun n => ?_)
      · simpa only [e, a, n, ↓reduceIte] using hk
      · refine C.test View.sel2 (fun b => C.bumps [490,487,488] ?_) (fun b => ?_)
        · refine C.test View.allowed (fun c => ?_) (fun c => ?_) <;>
            simpa [e, a, n, b, c] using hk
        · simpa [e, a, n, b] using hk
    · simpa [e, a] using hk
  · simpa [e] using hk

theorem hostPath {k : Bool → Prog} (hk : P (k v.isHost)) :
    P (askHost k) := by
  let inner := askEL2 fun enabled =>
    if enabled then testRegs hostBits (k true) (k false) else k false
  have hi (e : v.vhe = true) : P inner := by
    apply el2Path C
    cases a : v.active
    · simpa [View.isHost,e,a] using hk
    · exact C.test View.host (fun b => by simpa [View.isHost,e,a,b] using hk)
        (fun b => by simpa [View.isHost,e,a,b] using hk)
  refine C.test View.vhe (fun e => ?_) (fun e => ?_)
  · exact C.test View.el3
      (fun _ => C.bump (C.bumps [487,488] (hi e)))
      (fun _ => C.bumps [487,488] (hi e))
  · simpa [View.isHost,e] using hk

end

variable {er : Event → Event} {S T : SLab} {v : View} (hocc : SInvOccIndep S.sinv)
  (hv : ∀ s, S.sinv s → view s.regs = v)

include hv in
theorem selectCase (f : View → Bool) {a b : Prog}
    (yes : f v = true → SProgPair er S S T a a)
    (no : f v = false → SProgPair er S S T b b) :
    SProgPair er S S T (testRegs (fun r => f (view r)) a b)
      (testRegs (fun r => f (view r)) a b) := by
  intro s t h
  change SPairAt er S T _ (if f (view s.regs) then a.run else b.run)
    (if f (view t.regs) then a.run else b.run) s t
  rw [hv s h.2.1, hv t h.2.2]
  cases he : f v
  · exact no he s t h
  · exact yes he s t h

include hv hocc
theorem pairPath : PathClosed v (fun p => SProgPair er S S T p p) where
  test f _ _ := selectCase hv f
  bump := spair_bump hocc

theorem el2Query {k : Bool → Prog} (hk : SProgPair er S S T (k v.active) (k v.active)) :
    SProgPair er S S T (askEL2 k) (askEL2 k) :=
  el2Path (pairPath hocc hv) hk

theorem hostQuery {k : Bool → Prog} (hk : SProgPair er S S T (k v.isHost) (k v.isHost)) :
    SProgPair er S S T (askHost k) (askHost k) :=
  hostPath (pairPath hocc hv) hk

end IsaWitness.Forms.TwoRun.Simd
