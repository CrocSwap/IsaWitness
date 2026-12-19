/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePairDefs
public import IsaWitness.Release.TwoRun.StoreOffsetJoint
public import IsaWitness.Release.Export.FormsStepLoadStorePair
import IsaWitness.Release.TwoRun.StoreExit
import IsaWitness.Release.TwoRun.StoreDecode
public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
set_option autoImplicit false
noncomputable section

/-- Single-instruction STP offset reduction on the LSE2 pair-store path. -/
theorem stpOffsetStep (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (h : OffsetInput x s D va acc be)
    (real : Type) [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s =
      (do let _ ← offsetCall x va acc be s
          IsaWitness.Forms.Impl.LdstKit.speTail.run : SailM Unit) (offsetState x s) :=
  (decode data IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.D rfl rfl
    FormsStep.LoadStorePair.step_StpOffset real x pc s h.ready).trans
    (offsetOp _ x s D va acc be h)

/-- Precise error and state, including any events or partial effects of the memory call. -/
theorem stpOffsetFault (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (h : OffsetInput x s D va acc be)
    (real : Type) [SailReal real] (pc : Int) (e : Error exception) (t : State) :
    (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s = .error e t ↔
      offsetCall x va acc be s (offsetState x s) = .error e t := by
  rw [stpOffsetStep x s D va acc be h]
  exact speFault _ _ _ _

/-- The two calls share address, descriptor and endianness. Each supplies its own two lanes. -/
theorem stpOffsetPair (x : Fields) (s u : State) (D D' : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (er : Event → Event) (E : State → State → Prop)
    (S : SLab) (h : OffsetInput x s D va acc be) (k : OffsetInput x u D' va acc be)
    (idle : ∀ t, S.sinv t → Register.SPESampleInFlight.get t.regs = false)
    (calls : SPairAtE er E S (fun _ _ => True)
      (offsetCall x va acc be s) (offsetCall x va acc be u) (offsetState x s) (offsetState x u))
    (real : Type) [SailReal real] (pc : Int) :
    SPairAtE er E S (fun _ _ => True)
      (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s u := by
  unfold SPairAtE
  rw [stpOffsetStep x s D va acc be h, stpOffsetStep x u D' va acc be k]
  exact spePair er E S _ _ s u _ _ (pairEvents x.Rn (seen form s))
    (pairEvents x.Rn (seen form u)) idle calls

end
end IsaWitness.Release.TwoRun.Store
