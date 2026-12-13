/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P04
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P05
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P06
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P07
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P08
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P09
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P10
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P11
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P12
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P13
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P04
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P05
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P06
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S02P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S02P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S02P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.Pre.Stage3
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.Pre.Dbgdscr
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-! `CsAuto` lemmas `#cs_gen_stage` proves slowly or not at all (Kept stage 4): choiceState
projection frames bridged to `CsKeep`. `#prop_gen` skips a function whose lemma exists. -/

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs__get_PMSNEVFR_EL1 :
  (fun (x0 : BitVec 64) =>
    __get_PMSNEVFR_EL1 x0) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.__get_PMSNEVFR_EL1
    (x0 : BitVec 64) :
    CsKeep (__get_PMSNEVFR_EL1 x0) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs__get_PMSNEVFR_EL1 x0)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs__set_PMSNEVFR_EL1 :
  (fun (x0 : BitVec 64) =>
    __set_PMSNEVFR_EL1 x0) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.__set_PMSNEVFR_EL1
    (x0 : BitVec 64) :
    CsKeep (__set_PMSNEVFR_EL1 x0) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs__set_PMSNEVFR_EL1 x0)
