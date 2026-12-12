/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusEncInventory
public import IsaWitness.Std.Cycle.Proof.S3HypDefs
import IsaWitness.Std.Cycle.Proof.S3EsbScope

/-! # D338: the encoding census (`EncCensus` of `S3PartTakenFinalScopedEnc`, at `SysEncQ`) -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The encoding census** (D338): under `S3Hyp`, every inventory program meets `SysEncQ` at each call, i.e. the
decoded `MRS` / `MSR` fields are within their bit widths at every `.sys` read / write call. -/
theorem encCensusC : ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
    S3Hyp inv s c acc → ∀ f (w : FormWitness f), inv f = some w → ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).CallArgs @SysEncQ (fun _ => True) :=
  fun _ _ _ _ H f w hw real _ _ cs hcs fields => encProgs_inventory f w (H.invCanon f w hw) cs hcs real fields

/-- Pointwise bridge to any call condition that `SysEncQ` implies (e.g. `EncQ`, which inlines to the same body). -/
theorem encCensusC_mono {Q : ∀ {α : Type}, State → Call α → Prop} (hQ : ∀ {α : Type} (u : State) (c : Call α), SysEncQ u c → Q u c) :
    ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
    S3Hyp inv s c acc → ∀ f (w : FormWitness f), inv f = some w → ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).CallArgs @Q (fun _ => True) :=
  fun inv s c acc H f w hw real _ _ cs hcs fields =>
    callArgs_monoQ' (fun u call h => hQ u call h) _ (encCensusC inv s c acc H f w hw real cs hcs fields)

end

end IsaWitness.Std.Cycle.Proof
