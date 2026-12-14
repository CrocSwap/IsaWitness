/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Step.Interface.S3Prefix

public section
noncomputable section

/-! [P] (D903 3/11): Discharges `S3V2Top.Facts.s3_partPrefix`. -/
set_option autoImplicit false

namespace IsaWitness.Std.Cycle.Proof.S3V2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

private theorem stepReady_of_s3Hyp {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv s c acc) : StepReady s :=
  ⟨H.ready.cfg.debugOff,
   ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
    H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
   H.ready.cfg.cycleReady,
   H.hnoReset⟩

/-- **Discharges `S3V2Top.Facts.s3_partPrefix`** (D903 3/11). -/
theorem s3_partPrefix (canon : InventoryWitnesses)
    [hP : IsaWitness.ModelIface.Step.S3Prefix.Facts] :
    S3V2F.s3_partPrefix canon :=
  fun _ s _ _ H req s0 s1 hd hp =>
    hP.partPrefix_step s (stepReady_of_s3Hyp H) req s0 s1 hd hp

end IsaWitness.Std.Cycle.Proof.S3V2
