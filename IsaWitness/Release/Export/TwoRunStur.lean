/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturDefs
import IsaWitness.Release.TwoRun.SturOp
public import IsaWitness.Release.TwoRun.SturJoint
public import IsaWitness.Release.Export.FormsStepLoadStoreSingle
import IsaWitness.Release.TwoRun.StoreExit
import IsaWitness.Release.TwoRun.StoreDecode
public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.LoadStore.Stur
set_option autoImplicit false
noncomputable section

/-- Single-instruction STUR reduction with signed byte displacement. -/
theorem sturStep (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (h : SturInput x s D va acc)
    (real : Type) [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s =
      (do let _ ← sturCall x va acc s
          IsaWitness.Forms.Impl.LdstKit.speTail.run : SailM Unit) (sturState x s) :=
  (decodeWithBumps [4637,4638,4639] data IsaWitness.Forms.Impl.Forms.LoadStore.Stur.D rfl rfl
    FormsStep.LoadStoreSingle.step_Stur real x pc s h.ready).trans
    (sturOp _ x s D va acc h)

/-- Precise error and state, including any events or partial effects of the memory call. -/
theorem sturFault (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (h : SturInput x s D va acc)
    (real : Type) [SailReal real] (pc : Int) (e : Error exception) (t : State) :
    (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s = .error e t ↔
      sturCall x va acc s (sturState x s) = .error e t := by
  rw [sturStep x s D va acc h]
  exact speFault _ _ _ _

/-- The two calls share address and descriptor. Each supplies its own source value. -/
theorem sturPair (x : Fields) (s u : State) (D D' : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (er : Event → Event) (E : State → State → Prop)
    (S : SLab) (h : SturInput x s D va acc) (k : SturInput x u D' va acc)
    (idle : ∀ t, S.sinv t → Register.SPESampleInFlight.get t.regs = false)
    (calls : SPairAtE er E S (fun _ _ => True)
      (sturCall x va acc s) (sturCall x va acc u) (sturState x s) (sturState x u))
    (real : Type) [SailReal real] (pc : Int) :
    SPairAtE er E S (fun _ _ => True)
      (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s u := by
  unfold SPairAtE
  rw [sturStep x s D va acc h, sturStep x u D' va acc k]
  exact spePair er E S _ _ s u _ _ (sturEvents x s) (sturEvents x u) idle calls
end
end IsaWitness.Release.TwoRun.Store
