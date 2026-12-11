/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Forms.Branch.BL
public import IsaWitness.Std.Forms.Branch.IndirectCall
public import IsaWitness.Std.Forms.Branch.ReturnCore
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Forms.Branch.GcsPlan
import all IsaWitness.Std.Forms.Branch.BL
import all IsaWitness.Std.Forms.Branch.IndirectCall
import all IsaWitness.Std.Forms.Branch.ReturnCore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run

/-!
# S3 GCS Unreachability (`CallKind.gcsPush` / `CallKind.gcsPop`)

Closes S3-OPEN-OBLIGATIONS rows 1–4 (`gcsPush` in `BL`/`BLR`/`BLRA`, `gcsPop` in `RET`/`RETA`)
with zero new S3 hypotheses: under signed `S3Hyp.syncCfg` (`ExecFrame` / `ExecInvW`),
`EntryLivenessConfig.noGcs` gives `featureAt r .FEAT_GCS = false`, so `gcsSelected r = false`,
`gcsPushSites r = []`, and `gcsPushAt r = false`. Every `.gcsPush` and `.gcsPop` call in `Forms`
sits behind `.skip gcsPushSites (testRegs gcsPushAt ...)`, so those calls are unreachable and the
programs reduce directly to their non-GCS branches.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms IsaWitness.Std.Forms.Branch IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Under `ExecFrame`, `FEAT_GCS` is off (from `CycleSynchronousEntryConfig` → `EntryLivenessConfig`). -/
theorem noGcs_of_execFrame {r : Regs} (hF : ExecFrame r) :
    featureAt r .FEAT_GCS = false :=
  hF.1.1.2.2.2.2.2.2.2.1

/-- Under `ExecFrame`, `gcsSelected` is `false`. -/
theorem gcsSelected_false_of_execFrame {r : Regs} (hF : ExecFrame r) :
    gcsSelected r = false := by
  simp only [gcsSelected, noGcs_of_execFrame hF, Bool.false_and]

/-- Under `ExecFrame`, `gcsPushSites` is empty (`[]`). -/
theorem gcsPushSites_nil_of_execFrame {r : Regs} (hF : ExecFrame r) :
    gcsPushSites r = [] := by
  simp only [gcsPushSites, gcsSelected_false_of_execFrame hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Under `ExecFrame`, `gcsPushAt` is `false`. -/
theorem gcsPushAt_false_of_execFrame {r : Regs} (hF : ExecFrame r) :
    gcsPushAt r = false := by
  simp only [gcsPushAt, gcsSelected_false_of_execFrame hF, Bool.false_and]

/-- Under `ExecInvW`, `gcsPushSites` is empty (`[]`). -/
theorem gcsPushSites_nil_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    gcsPushSites u.regs = [] :=
  gcsPushSites_nil_of_execFrame hI.1.1.2.1

/-- Under `ExecInvW`, `gcsPushAt` is `false`. -/
theorem gcsPushAt_false_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    gcsPushAt u.regs = false :=
  gcsPushAt_false_of_execFrame hI.1.1.2.1

/-- Any GCS-gated `Prog` reduces directly to its non-GCS branch under `ExecFrame` (zero bump sites). -/
theorem skip_gcsPush_test_run {s : State} (hF : ExecFrame s.regs) (yes no : Prog) :
    (Prog.skip gcsPushSites (testRegs gcsPushAt yes no)).run s = no.run s := by
  simp only [Prog.run_skip, testRegs, Prog.run_test, gcsPushSites_nil_of_execFrame hF,
    skipState, List.foldl, gcsPushAt_false_of_execFrame hF, Bool.false_eq_true, ↓reduceIte]

/-- `BL.program` bypasses `.gcsPush` under `ExecFrame`, reducing to `BL.linkAndBranch`. -/
theorem bl_program_run_of_execFrame {s : State} (hF : ExecFrame s.regs) (imm : BitVec 26) :
    (BL.program imm).run s = (BL.linkAndBranch imm).run s :=
  skip_gcsPush_test_run hF _ _

/-- `Indirect.pushThenLink` (`BLR` / `BLRA`) bypasses `.gcsPush` under `ExecFrame`, reducing to `Indirect.linkTarget`. -/
theorem indirect_pushThenLink_run_of_execFrame {s : State} (hF : ExecFrame s.regs) (address : BitVec 64) :
    (Indirect.pushThenLink address).run s = (Indirect.linkTarget address).run s :=
  skip_gcsPush_test_run hF _ _

/-- `Return.targetCheck` (`RET` / `RETA`) bypasses `.gcsPop` under `ExecFrame`, reducing to `Return.tail`. -/
theorem return_targetCheck_run_of_execFrame {s : State} (hF : ExecFrame s.regs)
    (target : BitVec 64) (kind : GCSInstruction := .GCSInstType_PRET) :
    (Return.targetCheck target kind).run s = (Return.tail target).run s :=
  skip_gcsPush_test_run hF _ _

/-- Non-vacuous satisfiability witness for `S3GcsUnreachable`: the pilot state satisfies `ExecFrame`,
so `BL.program`, `Indirect.pushThenLink`, and `Return.targetCheck` all bypass GCS. -/
theorem s3_gcsUnreachable_sat :
    ∃ s : State, ExecFrame s.regs ∧
      gcsPushSites s.regs = [] ∧ gcsPushAt s.regs = false := by
  obtain ⟨s, hI⟩ := execInv_pilot
  exact ⟨s, hI.1.2.1, gcsPushSites_nil_of_execFrame hI.1.2.1, gcsPushAt_false_of_execFrame hI.1.2.1⟩


end

end IsaWitness.Std.Cycle.Proof
