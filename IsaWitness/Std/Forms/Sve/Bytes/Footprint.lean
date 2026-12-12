/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPReads.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def reads : List Loc := LdstKit.vectorMemoryReads ++ (List.finRange 16).map Loc.p
def loadWrites : List Loc := (List.finRange 32).map Loc.z ++ [Loc.bInt .SEE]
def storeWrites : List Loc := [Loc.bInt .SEE]
def calls (load : Bool) : List CallKind :=
  [.branchTargetException, .fpAccessTrap, .takeException, .spAlignmentFault,
    if load then .read else .write]

end IsaWitness.Std.Forms.Sve.Bytes
end
