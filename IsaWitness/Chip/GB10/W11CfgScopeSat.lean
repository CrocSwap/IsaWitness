/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundImp
public import IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms

/-!
# DISPRES-90 W11 (decisions 278, 329): non-vacuity of the configuration scope on GB10

The land theorem `s3_partTaken_bound_imp_of_closedPt` carries the kernel-maintained configuration (`MDSCR_EL1.EnSPM = 0`,
`PMUSERENR_EL0.SW = 0`, no `FEAT_S1PIE` / `FEAT_S1POE`) as run scope `CfgScope`, at each system-register call. Here, at the
GB10 mapped state of `CycleL2Sat` (the state of `s3Hyp_reachExec_sat`), the full `S3Hyp` and the decision-329 atoms of `CfgScope` hold
together (checked by the kernel; the decision-331 TDCC atom does not hold at this state), and a negative control shows `CfgScope` is not trivial. New file only.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.CycleEventsSat

namespace IsaWitness.Chip.GB10.W11CfgScopeSat

/-- **Non-vacuity (decision 278), the decision-329 atoms**: a full `S3Hyp` start state with `MDSCR_EL1.EnSPM = 0`,
`PMUSERENR_EL0.SW = 0` and no `FEAT_S1PIE` / `FEAT_S1POE`. (The decision-331 atom `MDSCR_EL1.TDCC = 1` is not set at this
state, which models `MDSCR_EL1 = 0`; a witness for it needs a TDCC variant of the mapped state.) -/
public theorem s3Hyp_cfgScope329_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc ∧
      enSpmAtom.holds s.regs = true ∧ pmuSwAtom.holds s.regs = true ∧
      featureAt s.regs .FEAT_S1PIE = false ∧ featureAt s.regs .FEAT_S1POE = false := by
  refine ⟨fullInventory, Mapped.st false, Mapped.wCfg false, Mapped.wAcc false,
    { toS3HypBase := mapped_base, hdataBacked := Mapped.dataBacked }, ?_⟩
  decide +kernel

/-- The mapped state is outside the decision-331 scope (`MDSCR_EL1.TDCC = 0` there): the TDCC witness is open. -/
theorem mapped_not_tdcc : tdccAtom.holds (Mapped.st false).regs = false := by decide +kernel

/-- Negative control: the same state with `MDSCR_EL1.EnSPM = 1` is outside `CfgScope`. -/
theorem cfgScope_negctl : ¬ CfgScope { Mapped.st false with regs := { (Mapped.st false).regs with
    bank_BitVec_64 := fun k => if k = .MDSCR_EL1 then BitVec.ofNat 64 (2^34) else (Mapped.st false).regs.bank_BitVec_64 k } } := by
  unfold CfgScope
  decide +kernel

end IsaWitness.Chip.GB10.W11CfgScopeSat
