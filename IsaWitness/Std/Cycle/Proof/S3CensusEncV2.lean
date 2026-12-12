/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusEnc
public import IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
public import IsaWitness.Std.Cycle.Proof.S3W11EncQ
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3W11EncQ

/-! # D338: the encoding census at surge-program-a's `EncQ` (`EncCensus := fun inv s c acc H => census_encQ H`) -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem sysEncQ_encQ {α : Type} (u : State) (c : Call α) (h : SysEncQ u c) : EncQ u c := by
  cases c <;> first | trivial | (rename_i op; cases op <;> first | trivial | (unfold EncQ EncRange; exact h))

/-- **The encoding census at `EncQ`** (D338). -/
theorem census_encQ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3Hyp inv s c acc) : ∀ f (w : FormWitness f), inv f = some w → ∀ (real : Type) [SailReal real]
      [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields,
        (cs.prog real fields).CallArgs @EncQ (fun _ => True) :=
  encCensusC_mono (fun u c h => sysEncQ_encQ u c h) inv s c acc H

end

end IsaWitness.Std.Cycle.Proof
