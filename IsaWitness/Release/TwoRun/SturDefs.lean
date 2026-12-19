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

open Forms.LoadStore.Stur

def sturStart (s : State) := advance [4637,4638,4639,4614,4615] (seen form s)

def sturState (x : Fields) (s : State) := front x.Rn (sturStart s)

structure SturInput (x : Fields) (s : State) (D : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) : Prop where
  ready : UserReady form s
  bti : btiFault (seen form s) = false
  sp : x.Rn.toNat = 31 → spBad (seen form s).regs = false
  drawn : draw (sturStart s) D
  address : base x.Rn (seen form s) + offset x = va
  access : descriptor (tc x) D (seen form s) = acc

def sturCall (x : Fields) (va : BitVec 64) (acc : AccessDescriptor) (s : State) : SailM Unit :=
  (Std.Mem.Call.write va (dbytes (dsz x)) acc
    (Model.BitVec.castWidth (storeData (dsz x) x.Rt (seen form s).regs))).run
end
end IsaWitness.Release.TwoRun.Store
