/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std

/-- With the taken flag clear, the ISB-specific setting has no effect on the
Sail profiling action. Both calls execute the same prelude and sampling path. -/
theorem ProfOp.run_speOnIsb (pc : BitVec 64) :
    (ProfOp.speOnIsb pc).run = SPEBranch (BitVec.addInt pc 4) .BranchType_DIR false false := by
  have pureBind {α β : Type} (a : α) (k : α → SailM β) :
      (EStateM.pure a).bind k = k a := by funext s; rfl
  unfold ProfOp.run SPEBranch
  simp only [SPEBranch__1, Bool.false_eq_true, ↓reduceIte, bind, pure, pureBind,
    Bool.false_and, Bool.not_true]

end IsaWitness.Std
end
