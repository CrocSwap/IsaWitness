/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdVectorStore.Defs
public import IsaWitness.Std.Kit.SveAccess.Reads

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

def predicates : List Loc := (List.finRange 16).map Loc.p

/-- The old predicate supplies the high bits if upper zeroing is disabled. -/
def reads : List Loc := BtiStep.btiReads ++ accessReads ++ SimdReg.lengthReads ++ predicates ++
  (List.finRange 31).map Loc.gpr

def writes : List Loc := predicates ++ [.nzcv, Loc.bInt .SEE]
def calls : List CallKind := [.branchTargetException, .fpAccessTrap, .takeException]
def choices : List Nat := [721, 137, 6, 5232, 514]

end IsaWitness.Std.Forms.Sve.Whilelo
end
