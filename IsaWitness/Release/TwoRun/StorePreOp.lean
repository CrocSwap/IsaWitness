/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StoreWriteback
public import IsaWitness.Release.TwoRun.StorePairOp

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

private theorem wbOk (rn : BitVec 5) (va : BitVec 64) (t : State) :
    (wbTail rn true false va).run t = .ok () (preEnd rn va t) := by
  have h : (wbTail rn true false va).run t = speTail.run (writeback rn va t) := by
    unfold wbTail setBase writeback wbRegs
    by_cases eq : rn.toNat = 31 <;>
      simp only [eq, ↓reduceIte, Bool.false_eq_true] <;> rfl
  rw [h]
  unfold speTail preEnd
  rw [testRun]
  dsimp only
  split <;> rfl

open Forms.LoadStore.StpPre

theorem preOp (b : Bool) (x : Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (be : Bool) (h : PreInput x s d va acc be) :
    (D b x).run (seen form s) =
      (match preCall x va acc be s (preState x s) with
        | .ok _ t => .ok () (preEnd x.Rn va t)
        | .error e t => .error e t) := by
  unfold D
  rw [h.disjoint]
  change (EodCases.eodW b
    (pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false true false false (tc x))).run _ = _
  rw [eodRun _ _ _ h.bti, pairRun _ _ _ _ _ _ _ _ d h.drawn h.sp h.lse,
    h.address, h.access, h.endian]
  simp only [preCall, preState, bind, EStateM.bind]
  cases pairCall (dsz x) x.Rt x.Rt2 va acc be (seen form s) (pairState x.Rn (seen form s))
  · exact wbOk _ _ _
  · rfl

theorem prePairEnd (er : Event → Event) (E : State → State → Prop) (S : SLab)
    (rn : BitVec 5) (va : BitVec 64) (a b s u : State) (m m' : SailM Unit)
    (ha : a.events = s.events) (hb : b.events = u.events)
    (hc : WbClosed rn va S)
    (calls : SPairAtE er E S (fun _ _ => True) m m' a b) :
    SResRelE er E S (fun _ _ => True) s u
      (match m a with
        | .ok _ t => .ok () (preEnd rn va t)
        | .error e t => .error e t)
      (match m' b with
        | .ok _ t => .ok () (preEnd rn va t)
        | .error e t => .error e t) := by
  unfold SPairAtE at calls
  cases hx : m a <;> cases hy : m' b <;>
    simp only [hx, hy, SResRelE, SameObs, ha, hb] at calls
  · rename_i x t y v
    have hw := wbLow hc calls.2.2
    simp only [preEnd, hc.idle _ hw.2.1, hc.idle _ hw.2.2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial,calls.2.1,hw⟩
  · exact calls
end
end IsaWitness.Release.TwoRun.Store
