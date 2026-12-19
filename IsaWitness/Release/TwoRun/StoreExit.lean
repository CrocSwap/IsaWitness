/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePairOp

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

theorem speOk (s : State) (h : Register.SPESampleInFlight.get s.regs = false) :
    speTail.run s = .ok () s := by
  unfold speTail
  rw [testRun]
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem speFault (m : SailM Unit) (s : State) (e : Error exception) (t : State) :
    (do let _ ← m
        speTail.run : SailM Unit) s = .error e t ↔ m s = .error e t := by
  simp only [bind, EStateM.bind]
  cases hm : m s with
  | error => rfl
  | ok a u =>
    change speTail.run u = .error e t ↔ _
    unfold speTail
    rw [testRun]
    split <;> exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem spePair (er : Event → Event) (E : State → State → Prop) (S : SLab)
    (a b s u : State) (m m' : SailM Unit)
    (ha : a.events = s.events) (hb : b.events = u.events)
    (idle : ∀ t, S.sinv t → Register.SPESampleInFlight.get t.regs = false)
    (calls : SPairAtE er E S (fun _ _ => True) m m' a b) :
    SResRelE er E S (fun _ _ => True) s u
      ((m >>= fun _ => speTail.run) a) ((m' >>= fun _ => speTail.run) b) := by
  unfold SPairAtE at calls
  simp only [bind, EStateM.bind]
  cases hx : m a <;> cases hy : m' b <;>
    simp only [hx, hy, SResRelE, SameObs, ha, hb] at calls
  · rename_i x t y v
    change SResRelE _ _ _ _ _ _ (speTail.run t) (speTail.run v)
    rw [speOk t (idle t calls.2.2.2.1), speOk v (idle v calls.2.2.2.2)]
    exact calls
  · exact calls

end
end IsaWitness.Release.TwoRun.Store
