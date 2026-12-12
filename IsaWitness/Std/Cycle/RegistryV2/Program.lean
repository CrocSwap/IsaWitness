/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Descriptor
public import IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
variable {model : String} {k : Key model}

/-- Data only. The registry does not extract a program from a proof. -/
structure Program (d : Descriptor k) where
  Fields : Type
  encode : Fields → BitVec 32
  cases : List (Case Fields)
  reads : List Loc
  lawful : Bool
  writes : List Loc
  calls : List CallKind
  choices : List Nat
  raises : Bool
  raiseKinds : List RaiseKind
  invisible : List Nat

end
end IsaWitness.Std.RegistryV2
