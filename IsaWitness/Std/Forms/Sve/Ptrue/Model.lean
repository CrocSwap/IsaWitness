/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Kit.RangeFold.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

/-- Tail of execute_PTRUE_P_S__ after the pattern count, with S = 0. -/
noncomputable def modelGenerate (pd : Fin 16) (n lanes size : Nat) (count : Int) : SailM Unit := do
  let init ← ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 5414)
    (Sail.Int.toNatChecked n)) : SailM (BitVec (Sail.Int.toNatChecked n)))
  let result ← (do
    let mut acc := init
    for i in [0:lanes -i 1:1]i do
      acc ← Elem_set acc i size (pbit size count i)
    pure acc : SailM (BitVec (Sail.Int.toNatChecked n)))
  pure ()
  P_set pd.val n (Sail.BitVec.castWidth result)

end IsaWitness.Std.Forms.Sve.Ptrue
end
