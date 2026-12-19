/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePairDefs

@[expose] public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

open Forms.LoadStore.StpPre

/-- Pre-index writeback with either data register overlapping a non-SP base
has constrained-unpredictable alternatives. This rule covers the disjoint case. -/
structure PreInput (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) : Prop
    extends PairInput form x.Rn (offset x) (tc x) s D va acc be where
  disjoint : ovST x = false

def preState (x : Fields) (s : State) := pairState x.Rn (seen form s)

def preCall (x : Fields) (va : BitVec 64) (acc : AccessDescriptor)
    (be : Bool) (s : State) := pairCall (dsz x) x.Rt x.Rt2 va acc be (seen form s)

def wbRegs (rn : BitVec 5) (va : BitVec 64) (r : Regs) : Regs :=
  if rn.toNat = 31 then { r with SP_EL0 := va }
  else Forms.AddSubShift.writeX64 rn va r

def writeback (rn : BitVec 5) (va : BitVec 64) (s : State) : State :=
  { s with regs := wbRegs rn va s.regs }

/-- SPE bookkeeping follows successful writeback. -/
def preEnd (rn : BitVec 5) (va : BitVec 64) (s : State) : State :=
  let t := writeback rn va s
  if Register.SPESampleInFlight.get t.regs then { t with regs := speGPR t.regs } else t

structure WbClosed (rn : BitVec 5) (va : BitVec 64) (S : SLab) : Prop where
  inv : ∀ r, S.lab.inv r → S.lab.inv (wbRegs rn va r)
  state : ∀ t, S.sinv t → S.sinv (writeback rn va t)
  idle : ∀ t, S.sinv t → Register.SPESampleInFlight.get t.regs = false
end
end IsaWitness.Release.TwoRun.Store
