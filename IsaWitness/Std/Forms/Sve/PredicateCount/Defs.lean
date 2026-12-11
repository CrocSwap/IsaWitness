/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.SveCount
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def elementsFor (elements : Int) (pattern : BitVec 5) : Int :=
  match pattern.toNat with
  | 0 => elements
  | 1 => if elements ≥ 1 then 1 else 0
  | 2 => if elements ≥ 2 then 2 else 0
  | 3 => if elements ≥ 3 then 3 else 0
  | 4 => if elements ≥ 4 then 4 else 0
  | 5 => if elements ≥ 5 then 5 else 0
  | 6 => if elements ≥ 6 then 6 else 0
  | 7 => if elements ≥ 7 then 7 else 0
  | 8 => if elements ≥ 8 then 8 else 0
  | 9 => if elements ≥ 16 then 16 else 0
  | 10 => if elements ≥ 32 then 32 else 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 29 => elements - elements % 4
  | 30 => elements - elements % 3
  | 31 => elements
  | _ => 0

end IsaWitness.Std.SveCount
end
