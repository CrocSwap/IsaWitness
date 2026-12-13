module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Run
public import Lean

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Det` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Det`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

-- CORE: two-run (relational) execution judgement. Oracle draws are keyed by (site, occurrence
-- counter), so two runs
-- of a query from states with equal registers can draw different values; `DetH` relates the two
-- results and lets one
-- tactic (`det_tac`) step both runs in lockstep, closing on equality of the fields the query
-- assigns.



end IsaWitness.Std.Translate.Proof
