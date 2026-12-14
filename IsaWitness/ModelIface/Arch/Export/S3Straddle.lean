/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg
import IsaWitness.ModelIface.Arch.Fetch.FetchLocal
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk
import IsaWitness.ModelIface.Arch.Translate.Internal.S3Straddle
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Flags
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared

public section
/-! [X] (D903): closed Arch-layer straddle & TakenInv facts for `Cycle.Proof.S3V2`. -/
set_option autoImplicit false

namespace IsaWitness.Export.ArchS3Straddle
variable [IsaWitness.ModelIface.ModelFacts.ForArch]

instance : IsaWitness.ModelIface.Arch.S3Straddle.Facts where
  cfgAt_sameVARange := fun s va vb h => IsaWitness.Std.UserView.cfgAt_sameVARange s vb va h
  txsz_ge_12 := IsaWitness.Std.ArchFacts.S3Straddle.txsz_ge_12_pf
  e0pd_upper_tcr := IsaWitness.Std.ArchFacts.S3Straddle.e0pd_upper_tcr_pf
  applyUpdate_get?_outside := IsaWitness.Std.UserView.applyUpdate_get?_outside
  inQuantity16_toNat := IsaWitness.Std.ArchFacts.S3Straddle.inQuantity16_toNat_pf
  offsetKept := IsaWitness.Std.Translate.offsetKept
  readDesc_writeDesc := IsaWitness.Std.Translate.readDesc_writeDesc
  readDesc_writeDesc_other := IsaWitness.Std.Translate.readDesc_writeDesc_other
  readDesc_congr := IsaWitness.Std.Translate.readDesc_congr
  leafUpdate_bits := fun a d af db u hu => by
    rw [IsaWitness.Std.Translate.leafUpdate_eq] at hu
    split at hu
    · cases hu
      exact ⟨IsaWitness.Std.Translate.updVal_flagsOnly d af db,
        IsaWitness.Std.Translate.updVal_getLsbD d af db⟩
    · nomatch hu
  tableBase0_aligned := IsaWitness.Std.Translate.tableBase0_aligned
  descAddr_aligned := IsaWitness.Std.Translate.descAddr_aligned
  nextTable_aligned := IsaWitness.Std.Translate.nextTable_aligned
  walkUpdateIsFlags := IsaWitness.Std.ArchFacts.walkUpdateIsFlags
  cfgAtSharedWalkControls := IsaWitness.Std.ArchFacts.cfgAtSharedWalkControls

end IsaWitness.Export.ArchS3Straddle
