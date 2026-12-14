/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Leaves
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts

/-! # Export `[X]` for `ModelIface.Step.S3DcVa.Facts` (D899) -/

namespace IsaWitness.ModelIface.Step.Export.S3DcVa
set_option autoImplicit false

public theorem facts [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3DcVa.Facts where
  dataAbort_receipt := IsaWitness.ModelIface.Step.S3DcVa.dataAbort_receipt_pf
  sysTrap24_receipt := IsaWitness.ModelIface.Step.S3DcVa.sysTrap24_receipt_pf
  dcByVa_leaves := IsaWitness.ModelIface.Step.S3DcVa.dcByVa_leaves_pf
  execInvW_same_regs := fun hr hti h => IsaWitness.ModelIface.Step.S3DcVa.sI_same_regs _ _ hr hti h

end IsaWitness.ModelIface.Step.Export.S3DcVa
