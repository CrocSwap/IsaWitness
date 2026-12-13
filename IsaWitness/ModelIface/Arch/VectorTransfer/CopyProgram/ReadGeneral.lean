/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.VectorTransfer.CopyProgram.Defs
import IsaWitness.ModelIface.Arch.VectorTransfer.CopyProgram.Defs

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorTransfer

/-! `readGeneral_run`, used by `Arch.Shadow.RegisterQueries`: moved down from
`Forms.VectorTransfer.CopyProgram`
(port layering fix; name unchanged). -/

theorem readGeneral_run (size : ElemSize) (n : Fin 32) (s : State) :
    X_read n.val size.bits s = .ok (readGeneral size n s.regs) s := by
  cases size
  case byte =>
    simpa [readGeneral, readGpr, ElemSize.bits, ElemSize.tag, apply_ite] using
        Regs.x_read8_total_spec n.val s n.isLt
  case half =>
    simpa [readGeneral, readGpr, ElemSize.bits, ElemSize.tag, apply_ite] using
        Regs.x_read16_total_spec n.val s n.isLt
  case word =>
    simpa [readGeneral, readGpr, ElemSize.bits, ElemSize.tag, apply_ite] using
        Regs.x_read32_total_spec n.val s n.isLt
  case double =>
    exact Regs.x_read64_total_spec n.val s n.isLt

end IsaWitness.Std.Forms.VectorTransfer
