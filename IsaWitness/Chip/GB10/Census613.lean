/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.Model.Regime

public section

/-! Census row 613: the `known` assertion of `ELStateUsingAArch32` (sail-inputs/03-v8_base.sail:3453.16-3453.17)
never fires on GB10. With no AArch32 at any level the call returns `.ok false` after its two draws, whatever level
and security state are asked (proof by modsys, landed here by the 613 owner). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness Std Chip Chip.GB10 Regime

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

/-- With no AArch32 at level `el`, `ELStateUsingAArch32 el secure` passes its assertion and returns `false`. -/
theorem census_elState_noA32 (el : BitVec 2) (secure : Bool) (s : State)
    (noA32 : haveAArch32EL s.regs el = false) :
    ELStateUsingAArch32 el secure s = .ok false (bumpState 488 (bumpState 487 s)) := by
  unfold ELStateUsingAArch32
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, elK_run]
  simp [elK, Regime.bump_regs, noA32, ArmFull.assert, PreSail.assert, pure_apply]

/-- Census row 613 on GB10: for any level and security state, `ELStateUsingAArch32` returns `.ok false`, so its
`known` assertion never fires. -/
theorem census_gb10_elState (el : BitVec 2) (secure : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    ELStateUsingAArch32 el secure s = .ok false (bumpState 488 (bumpState 487 s)) := by
  apply census_elState_noA32
  have f0 : featureAt s.regs .FEAT_AA32EL0 = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have f1 : featureAt s.regs .FEAT_AA32EL1 = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have f2 : featureAt s.regs .FEAT_AA32EL2 = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have f3 : featureAt s.regs .FEAT_AA32EL3 = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  rcases bit2_cases el with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [haveAArch32EL, f0, f1, f2, f3]

end IsaWitness.Chip.GB10
