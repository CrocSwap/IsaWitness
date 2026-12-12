/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdVectorStore.Defs
public import IsaWitness.Std.Kit.SveAccess.Reads

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

def vectors : List Loc := (List.finRange 32).map Loc.z

/-- The old Z register supplies the high bits if upper zeroing is disabled. -/
def reads : List Loc := BtiStep.btiReads ++ accessReads ++ SimdReg.lengthReads ++ vectors ++
  (List.finRange 31).map Loc.gpr ++ [.field .SP_EL0]

def writes : List Loc := vectors ++ [Loc.bInt .SEE]
def calls : List CallKind := [.branchTargetException, .fpAccessTrap, .takeException]
def choices : List Nat := [721, 137, 6, 5407, 514]

end IsaWitness.Std.Forms.Sve.Dup
end
