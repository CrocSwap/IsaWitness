/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.Dit.Dispatch
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace IsaWitness.Std.SysTable.Dit
theorem wrap_read (t : BitVec 5) :
    AArch64_SysRegRead 3 3 4 2 5 t.toNat =
      rawRead t (fun el => DIT_SysRegRead_80b5d608e76aa495 el 3#2 3#3 4#4 5#3 2#4 t.toNat)
          (currentELTail 3 3 4 2 5 t) := by
  simp only [AArch64_SysRegRead, Int.reduceBEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  change rawRead t (fun el => AArch64_AutoGen_SysRegRead el 3#2 3#3 4#4 5#3 2#4 t.toNat)
      (currentELTail 3 3 4 2 5 t) = _
  simp only [dit_read]


variable [IsaWitness.ModelIface.Step.StepFacts]
theorem wrap_write (t : BitVec 5) :
    AArch64_SysRegWrite 3 3 4 2 5 t.toNat =
      rawWrite t (fun el => DIT_SysRegWrite_cb82290c1722296d el 3#2 3#3 4#4 5#3 2#4 t.toNat) := by
  simp only [AArch64_SysRegWrite, Int.reduceBEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  change rawWriteT t (fun el r b =>
      AArch64_AutoGen_SysRegWriteRestoringXt el 3#2 3#3 4#4 5#3 2#4 t.toNat r b)
    (fun _ => pure ()) = _
  rw [rawWrite_restoringXt]
  simp only [dit_write]


end IsaWitness.Std.SysTable.Dit
