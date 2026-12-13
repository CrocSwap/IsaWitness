/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.Class
import IsaWitness.Cycle.Proof.S3V2.Top

public section

/-! [X] (D869, Release input) The thin S3 V2 classification (`S3ClassifiedV2G`, the `s3` card
field without its inventory witness) from cycle-design S3 V2 top
(`s3ClassifiedScopedV2_of_parts` + `s3_partTaken_final_scoped357CfgW`) over the OPEN classes
`S3V2Top.Leaves` / `S3V2Top.Facts canon`. The non-class premises of the top are named below
(verbatim types of its binders) and stay hypotheses of Release, with `DcLeavesResV2 canon` and
`PartSeeRetryV2 canon`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

/-- `census` premise of `s3_partTaken_final_scoped357CfgW`. -/
@[expose] def CensusPremise (canon : InventoryWitnesses) : Prop :=
  ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor), S3HypFullG canon inv s c acc →
    PartTakenInventoryCensus2 @CensusEncQV2 inv

/-- `drawsSafe` premise of `s3_partTaken_final_scoped357CfgW`. -/
@[expose] def DrawsSafePremise (canon : InventoryWitnesses) : Prop :=
  ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor), S3HypFullG canon inv s c acc →
    ∀ (f : Form) (w : FormWitness f), inv f = some w →
    ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
      [IsaWitness.ModelIface.Model.SailReal.Laws real] (cs : Case w.spec.Fields),
      cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).DrawsSafe

/-- `runAll` premise of `s3ClassifiedScopedV2_of_parts` at the card scope. -/
@[expose] def RunAllPremise (canon : InventoryWitnesses) : Prop :=
  ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real] (inv : InventoryWitnesses)
    (s : IsaWitness.Std.State) (c : Translate.Cfg)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor), S3HypFullG canon inv s c acc →
    CfgScope s → ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
    RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL = 0#2 → ExecW sX t)
      ((cs.prog real d.fields).run sExec)

theorem s3Classified (canon : InventoryWitnesses) [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] (census : CensusPremise canon)
    (drawsSafe : DrawsSafePremise canon) (dcRes : DcLeavesResV2 canon)
    (runAll : RunAllPremise canon) (retry : PartSeeRetryV2 canon) :
    S3ClassifiedV2G canon @LandScopeQ357S :=
  s3ClassifiedScopedV2_of_parts (canon := canon) runAll
    (s3_partTaken_final_scoped357CfgW (canon := canon) census drawsSafe dcRes) retry

end IsaWitness.Export.S3
