/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectWalk
public import IsaWitness.Forms.Export.Inventory
public meta import IsaWitness.Release.SvcOnly.DirectWalk

@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
namespace IsaWitness.Release.Export.SvcOnly.DirectKit

def Checked (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [Sail.SailReal real] x,
      (cs.prog real x).CallArgs @directArg (fun _ => True)

theorem nil : Checked [] := fun _ h => nomatch h

theorem cons {f : Form} (d : FormData f) (hd : fullInstance.data f = some d)
    (ok : d.AllProgs (·.Direct d.calls)) {fs : List Form} (tail : Checked fs) :
    Checked (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | hm
  · unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
    split at hw
    · rename_i d' hd'
      cases Option.some.inj (hd'.symm.trans hd)
      cases Option.some.inj hw
      intro cs hc real _ x
      exact (ok cs hc real x).args _
    · rename_i hn; rw [hd] at hn; cases hn
  · exact tail g hm w hw

theorem append {xs ys : List Form} (hx : Checked xs) (hy : Checked ys) : Checked (xs ++ ys) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hx g h
  · exact hy g h

end IsaWitness.Release.Export.SvcOnly.DirectKit
