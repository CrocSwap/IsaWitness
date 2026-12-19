/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `EntryLivenessKinds` — `PartTakenTerm` non-terminal call lemmas -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Memory calls are never `PartTakenTerm`. -/
theorem not_partTakenTerm_mem {α : Type} (c : Mem.Call α) : ¬ PartTakenTerm (Call.mem c) := id

/-- Exception calls are never `PartTakenTerm`. -/
theorem not_partTakenTerm_exc (c : Exc) : ¬ PartTakenTerm (Call.exc c) := id

/-- Barrier calls are never `PartTakenTerm`. -/
theorem not_partTakenTerm_barrier (b : Barrier) : ¬ PartTakenTerm (Call.barrier b) := id

/-- Extended barrier calls are never `PartTakenTerm`. -/
theorem not_partTakenTerm_barrierExt (b : Barrier) : ¬ PartTakenTerm (Call.barrierExt b) := id

/-- `Call.sys (.writePState _ _)` is a `PartTakenTerm`. -/
theorem partTakenTerm_sys_writePState (f : PSTATEField) (v : BitVec 4) :
    PartTakenTerm (Call.sys (.writePState f v)) := trivial

end IsaWitness.Cycle.Proof.User.Syndrome
