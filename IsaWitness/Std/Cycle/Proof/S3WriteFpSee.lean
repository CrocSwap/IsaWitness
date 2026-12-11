/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Model.UserView.LocAlg.Defs

/-!
# `WriteFpOK [SEE]`, once

The pilot footprint `[.bInt .SEE]` passes `writeFpOK_of_strict`: at EL1 and EL3 its entry footprint is pairwise
disjoint and duplicate-free. The `decide` costs about 10 s of elaboration and kernel time; it was repeated in 13
satisfiability proofs, which now cite `writeFpOK_SEE`.
-/

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof

public section

/-- The pilot footprint `[.bInt .SEE]` is a valid write footprint (`writeFpOK_of_strict` by `decide`). -/
theorem writeFpOK_SEE : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
  unfold Exception.Disj
  rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩

end

end IsaWitness.Std.Cycle.Proof
