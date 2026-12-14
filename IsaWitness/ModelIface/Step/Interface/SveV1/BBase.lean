/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BWalk
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false

open LdstKit SimdAccess SimdLength Mem

def accSVEV2 (memop : MemOp) (nontemporal contiguous tagchecked : Bool)
    (seed : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { accASIMD0 memop nontemporal tagchecked seed r with
    acctype := .AccessType_SVE, contiguous := contiguous }

/-- `CreateAccDescSVE` as a program form, any streaming mode. -/
def accSVEProgV2 (memop : MemOp) (nontemporal contiguous tagchecked : Bool)
    (k : AccessDescriptor → Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun seed =>
    .skip accVectorSites (.peek (accSVEV2 memop nontemporal contiguous tagchecked seed) k)

def selectBase (rn : BitVec 5) (active : Bool) (idle fetch : Prog) : Prog :=
  if !active then
    if rn.toNat == 31 then
      .choose 514 .bool fun check => if check then spCheckProg idle else idle
    else idle
  else if rn.toNat == 31 then spCheckProg fetch else fetch

def base (rn : BitVec 5) (r : Regs) : BitVec 64 :=
  if rn.toNat == 31 then r.SP_EL0 else (r.gpr[rn.toNat]?).getD 0

def pValue (pg : Fin 16) (p : Nat) (r : Regs) : BitVec p :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb r._P[pg] (Sail.Int.toNatChecked (p -i 1)) 0)

def zValue (zt : Fin 32) (vl : Nat) (r : Regs) : BitVec vl :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb r._Z[zt] (Sail.Int.toNatChecked (vl -i 1)) 0)

def readSized {α : Type} (value : Regs → α) (k : α → Prog) : Prog :=
  testRegs streaming (lengthSetup true (.peek value k)) (lengthSetup false (.peek value k))

end IsaWitness.Std.SveV1.Bytes
