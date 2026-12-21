/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.CycleEnd.KitDefs
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleEnd.Guarded
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
/-!
# `ModelIface.Step.Export.CycleEndAgree`: `__CycleEnd` agreement (D2278(3))

The claim, proved (`statement`, `obsStatement`), and its parts:
* `Statement`: under `PmeOff` (`EDECR.PME = 0`), `__CycleEnd ()` is a function of `cycReads`
  (Doug D2292). `ObsStatement`, the observable form (agreement on every non-timing write), follows
  from it (`obsStatement_of_statement`), and so does `ObsPubStatement`, without `__GIC_Pending` and
  `EventRegister` (`obsPub`). All three are proved: `statement`, `obsStatement`, `obsPubStatement`.
  They are per-cycle-end lemmas; their use across two runs needs the ambient PMU/SPE/BRBE agreement
  invariant (pending Doug).
* `Debug.Off s` gives `PmeOff s` (`pmeOff_of_off`). States that differ only in `NZCV` and a
  general-purpose register agree on `cycReads ++ obsPub` (`agree_gpr_nzcv`).
* `AArch64_PMUCycle ()` and `AArch32_PMUCycle ()` agree over `cycReads` under `PmeOff`
  (`aarch64_PMUCycle_guarded`, `aarch32_PMUCycle_guarded`).
* `cycReads` holds no general-purpose, SIMD/SVE or `FFR` register, no `_PC` and not `NZCV`.
* `SPECycle ()` is a function of six locations (`speCycle_requires`).
* `CheckForPMUOverflow ()` agrees over `cycReads` under `PmeOff`: its halt test answers `false`
  (`checkForPMUOverflow_guarded`).
* The callees of `__CycleEnd` other than `Halt` and the four guarded functions
  (`CheckForPMUOverflow`, `AArch64_PMUCycle`, `AArch32_PMUCycle`, `__CycleEnd`) are proved in
  `CycleEnd.Slice1`-`3`.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.CycleEndAgree
set_option autoImplicit false

export IsaWitness.Std.Debug.CycleEnd (cycReads timingReads traceReads featureReads configReads
  pstateReads timingLocs obsWrites obsPub PmeOff GuardedRequires Statement ObsStatement
  ObsPubStatement speCycReads)

/-- The observable form follows from `Statement`. -/
theorem obsStatement_of_statement (h : Statement) : ObsStatement :=
  IsaWitness.Std.Debug.CycleEnd.obsStatement_of_statement h

/-- `cycReads` holds no general-purpose register. -/
theorem cycReads_disj_gpr :
    (((List.finRange 31).map Loc.gpr).all fun l => cycReads.all fun w => !w.overlaps l) = true :=
  IsaWitness.Std.Debug.CycleEnd.cycReads_disj_gpr

/-- `cycReads` holds no SIMD/SVE register (`Z`, its `V` view, `P`). -/
theorem cycReads_disj_simd :
    (((List.finRange 32).map Loc.z ++ (List.finRange 32).map Loc.vlow ++
      (List.finRange 16).map Loc.p).all fun l => cycReads.all fun w => !w.overlaps l) = true :=
  IsaWitness.Std.Debug.CycleEnd.cycReads_disj_simd

/-- `cycReads` holds neither `NZCV`, `FFR` nor `_PC`. -/
theorem cycReads_disj_flags_ffr_pc :
    (([.nzcv, .field ._FFR, .field ._PC] : List Loc).all
      fun l => cycReads.all fun w => !w.overlaps l && !l.overlaps w) = true :=
  IsaWitness.Std.Debug.CycleEnd.cycReads_disj_flags_ffr_pc

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `SPECycle ()` (the SPE sample counters and the `PMBIRQ` line) is a function of `speCycReads`. -/
theorem speCycle_requires : ActionRequires speCycReads (SPECycle ()) :=
  IsaWitness.Std.Debug.CycleEnd.speCycle_requires

/-- `CheckForPMUOverflow ()` agrees over `cycReads` under `PmeOff`. -/
theorem checkForPMUOverflow_guarded :
    GuardedRequires PmeOff cycReads (CheckForPMUOverflow ()) :=
  IsaWitness.Std.Debug.CycleEnd.checkForPMUOverflow_g

/-- `AArch64_PMUCycle ()` agrees over `cycReads` under `PmeOff`. -/
theorem aarch64_PMUCycle_guarded : GuardedRequires PmeOff cycReads (AArch64_PMUCycle ()) :=
  IsaWitness.Std.Debug.CycleEnd.aarch64_PMUCycle_g

/-- `AArch32_PMUCycle ()` agrees over `cycReads` under `PmeOff`. -/
theorem aarch32_PMUCycle_guarded : GuardedRequires PmeOff cycReads (AArch32_PMUCycle ()) :=
  IsaWitness.Std.Debug.CycleEnd.aarch32_PMUCycle_g

/-- **D2278(3)**: under `PmeOff`, `__CycleEnd ()` is a function of `cycReads`. -/
theorem statement : Statement := IsaWitness.Std.Debug.CycleEnd.statement

/-- **D2278(3)**, observable form: agreement on every non-timing write. -/
theorem obsStatement : ObsStatement := IsaWitness.Std.Debug.CycleEnd.obsStatement

/-- **D2278(3)**, public-observable form: without `__GIC_Pending` and `EventRegister`. -/
theorem obsPubStatement : ObsPubStatement := IsaWitness.Std.Debug.CycleEnd.obsPubStatement

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- Neither `NZCV` nor any general-purpose register overlaps `cycReads ++ obsPub`. -/
theorem pub_disj_gpr_nzcv :
    ((cycReads ++ obsPub).all fun l =>
      !Loc.nzcv.overlaps l && (List.finRange 31).all fun i => !(Loc.gpr i).overlaps l) = true := by
  decide

/-- Changing `NZCV` and a general-purpose register (copied from any `src`) keeps agreement on
`cycReads ++ obsPub`. -/
theorem agree_gpr_nzcv [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    (src r : Regs) (i : Fin 31) :
    Agree (cycReads ++ obsPub) r ((Loc.gpr i).copy src (Loc.nzcv.copy src r)) := by
  intro l hl
  have h := List.all_eq_true.1 pub_disj_gpr_nzcv l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    forall_const] at h
  exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
    (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Copy.Facts.Loc_copy_frame _ l h.1 src r)
    (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Copy.Facts.Loc_copy_frame _ l (h.2 i) src _)
    l (List.mem_singleton_self l)

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- `Debug.Off` gives `PmeOff` (`NoHaltConfig.edecr`, `EDECR.PME = 0`). -/
theorem pmeOff_of_off {s : State} (off : IsaWitness.Std.Debug.Off s) : PmeOff s :=
  off.noHalt.edecr.2.2.2

end IsaWitness.ModelIface.Step.CycleEndAgree
