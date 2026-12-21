/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- A stage-1 result `r` (fault record, output descriptor) realises the spec outcome `o`. -/
def S1Out (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (f : FaultRecord) (o :
    Outcome)
    (r : FaultRecord × AddressDescriptor) : Prop :=
  match o with
  | .ok pa a nG gp => r.1.statuscode = Fault.Fault_None ∧ Agrees s va acc c (.ok pa a nG gp) r.2
  | .fault k l => r.1.statuscode = k.code ∧ r.1.level = (l : Int) ∧ r.1.access = f.access ∧
    r.1.secondstage = false ∧ r.1.gpcf.gpf = f.gpcf.gpf

end IsaWitness.Std.Translate.Proof
