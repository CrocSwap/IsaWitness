/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! `seg5` without the synchronous-error barrier is `head5`, then `post5`, then `catchEoi`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem seg5_split (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (from_32 :
    Bool)
    (vo : Int) (spsr : BitVec 64) :
    seg5 el rec ret off false from_32 vo spsr =
      (head5 el rec ret off false from_32 vo spsr >>= fun _ =>
        post5 el rec ret off false from_32 vo spsr >>= fun _ => catchEoi) := by
  simp only [seg5, seg6, head5, post5, catchEoi, bind_assoc, Bool.false_eq_true, if_false,
      pure_bind, ite_bind_eq]

end IsaWitness.Std.Exception
