/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePreDefs
public import IsaWitness.Release.TwoRun.StorePreJoint
public import IsaWitness.Release.Export.FormsStepLoadStorePair
import IsaWitness.Release.TwoRun.StorePreOp
import IsaWitness.Release.TwoRun.StoreDecode
public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.LoadStore.StpPre
set_option autoImplicit false
noncomputable section

/-- Single-instruction STP pre-index reduction on the LSE2 pair-store path. -/
theorem stpPreStep (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (h : PreInput x s D va acc be)
    (real : Type) [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s =
      (match preCall x va acc be s (preState x s) with
        | .ok _ t => .ok () (preEnd x.Rn va t)
        | .error e t => .error e t) :=
  (decode data IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.D rfl rfl
    FormsStep.LoadStorePair.step_StpPre real x pc s h.ready).trans
    (preOp _ x s D va acc be h)

/-- Precise error and state, including any events or partial effects of the memory call. -/
theorem stpPreFault (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (h : PreInput x s D va acc be)
    (real : Type) [SailReal real] (pc : Int) (e : Error exception) (t : State) :
    (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s = .error e t ↔
      preCall x va acc be s (preState x s) = .error e t := by
  rw [stpPreStep x s D va acc be h]
  cases preCall x va acc be s (preState x s) <;> simp

/-- The two calls share address, descriptor and endianness. Each supplies its own two lanes. -/
theorem stpPrePair (x : Fields) (s u : State) (D D' : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (er : Event → Event) (E : State → State → Prop)
    (S : SLab) (h : PreInput x s D va acc be) (k : PreInput x u D' va acc be)
    (closed : WbClosed x.Rn va S)
    (calls : SPairAtE er E S (fun _ _ => True)
      (preCall x va acc be s) (preCall x va acc be u) (preState x s) (preState x u))
    (real : Type) [SailReal real] (pc : Int) :
    SPairAtE er E S (fun _ _ => True)
      (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit) s u := by
  unfold SPairAtE
  rw [stpPreStep x s D va acc be h, stpPreStep x u D' va acc be k]
  exact prePairEnd er E S x.Rn va _ _ s u _ _ (pairEvents x.Rn (seen form s))
    (pairEvents x.Rn (seen form u)) closed calls

/-- Successful base update, before any profiling update, changes only the base. -/
theorem stpPreWriteback (rn : BitVec 5) (va : BitVec 64) :
    (if rn.toNat = 31 then IsaWitness.Forms.Impl.LdstKit.spFp
      else IsaWitness.Forms.Impl.LdstKit.xFp rn).Frames (wbRegs rn va) ∧
    ∀ s, base rn (writeback rn va s) = va := baseFrame rn va
end
end IsaWitness.Release.TwoRun.Store
