/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns

@[expose] public noncomputable section
namespace IsaWitness.Std.UserView.Decode.CacheWalk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Exception
set_option autoImplicit false

/-- Returned stage-one faults and the normal descriptor carry the result separately. -/
def HostStageOnePost (acc : AccessDescriptor) (r : FaultRecord × AddressDescriptor) : Prop :=
  (r.1.statuscode = .Fault_None → IsFault r.2 = false) ∧
    (r.1.statuscode ≠ .Fault_None → TranslationFaultShape r.1 ∧ r.1.access = acc)

/-- Verbatim from `Arch.Translate.Defs.L2.Loop` (not in the Arch interface). -/
abbrev S1Tup := AccessDescriptor × AddressDescriptor × BitVec 128 × FaultRecord × BitVec 128 ×
    BitVec 128 × Bool ×
  Bool × TTWState

end IsaWitness.Std.UserView.Decode.CacheWalk
