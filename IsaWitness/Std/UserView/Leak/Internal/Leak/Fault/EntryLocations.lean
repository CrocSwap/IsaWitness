/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Defs.EntryFps
import all IsaWitness.Std.Arch.Exception.Defs.SveRestore
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.ArchFacts IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

private theorem separate (el : BitVec 2) (target : el = EL1 ∨ el = EL2) :
    ∀ l ∈ translationControlLocs, l = .pstate .EL ∨ l = .pstate .nRW ∨
      ∀ y ∈ entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe),
        LocAlg.overlap l y = false := by
  have check : translationControlLocs.all (fun l =>
      decide (l = .pstate .EL) || decide (l = .pstate .nRW) ||
      (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).all
        (fun y => !LocAlg.overlap l y)) = true := by
    rcases target with rfl | rfl <;> decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc] using check
end IsaWitness.Std.Leak.AtEL
