/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.DcClosed
public import IsaWitness.Cycle.Proof.S3V2.DcKitInst

/-!
# [X] S3 V2 `dcLeavesResV2_proved` export (D879 CP2 / D1009)

Exports `S3V2F.dcLeavesResV2_proved canon` and `DcKit canon` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3Dc
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.DcClosed
open IsaWitness.Cycle.Proof.S3V2.DcKitInst

public section

theorem dcKit {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.S3DcVa.Facts]
    [IsaWitness.ModelIface.Arch.S3ReachEsb.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] :
    DcKit canon :=
  dcKit_proved

theorem dcLeavesResV2 {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] [DcKit canon] :
    S3V2F.dcLeavesResV2_proved canon :=
  dcLeavesResV2_proved

theorem dcLeavesResV2_closed {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    [IsaWitness.ModelIface.Step.S3DcVa.Facts]
    [IsaWitness.ModelIface.Arch.S3ReachEsb.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] :
    S3V2F.dcLeavesResV2_proved canon :=
  haveI : DcKit canon := dcKit_proved
  dcLeavesResV2_proved

end

end IsaWitness.Export.S3Dc
