/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi

@[expose] public noncomputable section

namespace IsaWitness.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- A function in an ELF: entry offset from the load base, length in bytes, and code. -/
structure Image where
  entry : Nat
  len : Nat
  code : List (BitVec 8)

/-- The function's entry address at load base `base`. -/
def Image.start (img : Image) (base : VA) : VA := addr base img.entry

/-- `va` lies in the function's text `[base + entry, base + entry + len)`. -/
def Image.InText (img : Image) (base va : VA) : Prop :=
  ∃ k, k < img.len ∧ va = addr (img.start base) k

end IsaWitness.Std.UserView.Abi
