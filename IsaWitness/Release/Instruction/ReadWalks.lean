/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv

public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Release.Instruction
set_option autoImplicit false

/-- Memory after zero or more non-writing translation walks under the initial controls.
Each walk selects an actual alternative, including any access-flag update on a fault. -/
inductive ReadWalks (s : State) : Std.ExtHashMap Nat (BitVec 8) → Prop where
  | start : ReadWalks s s.mem
  | step {m va c} {acc : Access} {alt : Alt} (prior : ReadWalks s m)
      (cfg : cfgAt s va = some c) (read : acc.write = false)
      (member : alt ∈ (translate c (memOf { s with mem := m }) acc va).alts) :
      ReadWalks s (applyUpdate c.ee m alt.update)

end IsaWitness.Release.Instruction
end
