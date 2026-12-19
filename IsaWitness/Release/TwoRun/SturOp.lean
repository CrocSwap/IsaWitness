/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturDefs
public import IsaWitness.Release.TwoRun.StorePairOp

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

open Forms.LoadStore.Stur

theorem sturEvents (x : Fields) (s : State) : (sturState x s).events = s.events := by
  simp only [sturState, sturStart, frontEvents, advEvents, seen]

theorem sturOp (b : Bool) (x : Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (h : SturInput x s d va acc) :
    (D b x).run (advance [4637,4638,4639] (seen form s)) =
      (do let _ ← sturCall x va acc s
          speTail.run : SailM Unit) (sturState x s) := by
  change (EodCases.eodW b
    (storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x))).run _ = _
  have hb : btiFault (advance [4637,4638,4639] (seen form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold storeProg
  rw [bumpRun, bumpRun]
  have sp : x.Rn.toNat = 31 → spBad (sturStart s).regs = false := h.sp
  erw [accessRun x.Rn (tc x) (sturStart s) d h.drawn sp]
  simp only [storeDataProg, Bool.false_eq_true, ↓reduceIte, peekRun, frontRegs]
  have ha : base x.Rn (sturStart s) + offset x = va := h.address
  have hd : descriptor (tc x) d (sturStart s) = acc := h.access
  rw [ha,hd]
  rfl
end
end IsaWitness.Release.TwoRun.Store
