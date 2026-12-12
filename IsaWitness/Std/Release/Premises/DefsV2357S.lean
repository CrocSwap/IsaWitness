/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.Defs
public import IsaWitness.Std.Cycle.Proof.S3Word357FetchDefs

/-!
# The L1 cycle-start premises, structural word version (D368; definitions only)

`L1CycleStartPremises357S` is `L1CycleStartPremises` (decision 186) with `WordPremises357S` in place of `WordPremises`:
the word premises plus `WordFetch357S`, the structural word scope of `LandScopeQ357S` (A30 and the D322/D332/D335/D357
register cuts) at every successful fetch alternative. The configuration stays a state premise (`CfgScope`, D363).
The decision 186 grouping is unchanged and kept beside it.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- The word premises and the structural word scope at every successful fetch alternative. -/
structure WordPremises357S (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop
    extends WordPremises inv s c acc where
  word357 : WordFetch357S s c acc

/-- **The L1 cycle-start premises, structural word version (D368).** -/
structure L1CycleStartPremises357S (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) :
    Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises357S inv s c acc
  runState : RunPremises s c acc

end

end IsaWitness.Std.Release
