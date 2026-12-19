/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section

namespace IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The little-endian instruction word of four code bytes (as `fetchWord?` assembles it). -/
def codeWord (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0).cast (of_decide_eq_true rfl)

/-- The four bytes at `pc` are EL0-readable with values `b0 … b3` and EL0-executable. -/
def CodeAtPC (s : State) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8) : Prop :=
  el0ReadByte? s pc = some b0 ∧ el0ReadByte? s (pc + 1) = some b1 ∧
    el0ReadByte? s (pc + 2) = some b2 ∧ el0ReadByte? s (pc + 3) = some b3 ∧
    (el0FetchPA? s pc).isSome ∧ (el0FetchPA? s (pc + 1)).isSome ∧
    (el0FetchPA? s (pc + 2)).isSome ∧ (el0FetchPA? s (pc + 3)).isSome

end IsaWitness.Release.Export.CodeFetchView
