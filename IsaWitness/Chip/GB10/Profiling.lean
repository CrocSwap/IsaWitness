/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.Model.EndOfDecode

@[expose] public section

open ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 20000

/-- The RME guard of the alternate PARTID-space query is false on GB10. -/
theorem gb10_haveRme_off (s : State) (m : MatchesChipFull gb10 s.regs) :
    HaveRME () s = .ok false s := by
  unfold HaveRME
  rw [feature_run, featureAt_of_commonFeature (matchesChip_of_full m) gb10_no_rme]

/-- The branch-recording guard is false on both GB10 core types. -/
theorem gb10_haveBrbExt_off (s : State) (m : MatchesChipFull gb10 s.regs) :
    HaveBRBExt () s = .ok false s := by
  unfold HaveBRBExt
  have off : gb10.commonFeature .FEAT_BRBE = some false := by decide
  rw [feature_run, featureAt_of_commonFeature (matchesChip_of_full m) off]


end IsaWitness.Chip.GB10
