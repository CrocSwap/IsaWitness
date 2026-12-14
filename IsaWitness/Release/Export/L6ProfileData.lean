/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ProfileKit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6Retry
namespace IsaWitness.Release.Export.L6Profile
set_option autoImplicit false

def ProfileData {f : Form} (d : FormData f) : Prop :=
  (∀ k ∈ d.calls, k ∉ censusExcludedCalls) ∧ CallKind.takeException ∉ d.calls ∧
  ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, ProfileOrder (cs.prog real x)

theorem profileCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (h : ProfileData d) (rest : CheckedProfile fullInventory
        fs) :
    CheckedProfile fullInventory (f :: fs) := by
  refine CheckedProfile.cons (fun w hw => ?_) rest
  have can : fullInventory f = some (fullInstance.valid f d eq).toWitness := by
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
    split
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      rfl
    · rename_i hd
      rw [eq] at hd
      cases hd
  obtain rfl := Option.some.inj (can.symm.trans hw)
  exact h

end IsaWitness.Release.Export.L6Profile
