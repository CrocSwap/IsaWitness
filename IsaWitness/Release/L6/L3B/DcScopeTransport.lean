/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.L6DcScope

@[expose] public noncomputable section

/-! # L6 Lane L3B (`M7`): `DcScopeTransport` — `DcScope` across equal regs & mem (Row 149) -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Release.L6.L3B
set_option autoImplicit false

/-- **D1167 `DcScopeTransport` (Row 149)**: transport `DcScope s va acc c` to any state `t` with
identical `regs` and `mem` (no tag equality and no extra `cfgAt`/`runVal` hypotheses). -/
theorem dcScope_same_regs_mem
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : DcScope s va acc c) (hregs : t.regs = s.regs) (hmem : t.mem = s.mem) :
    DcScope t va acc c :=
  IsaWitness.ModelIface.Arch.Export.L6DcScope.dcScope_of_regs_mem scope hregs hmem

end IsaWitness.Release.L6.L3B
