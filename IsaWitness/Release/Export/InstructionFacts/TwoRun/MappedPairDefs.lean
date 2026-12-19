/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.UserMappedPageDefs

@[expose] public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
open IsaWitness.Std
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)

/-- `start` extended with 8 more backed RAM bytes at `0x20008..0x2000f` (all `none` in `start`,
hence automatically disjoint from every page-table byte by `loadScope.descMem`), witnessing
16-byte `LDP` at `VA 0#64 → PA 0x20000`. -/
noncomputable def start16 : State :=
  { start with mem := (List.range 8).foldl (fun m i => m.insert (0x20008 + i) 0#8) start.mem }

end IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
