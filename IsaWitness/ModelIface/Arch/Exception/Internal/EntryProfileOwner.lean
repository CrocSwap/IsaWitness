/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityState
import IsaWitness.ModelIface.Arch.Exception.Internal.BACongr
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! Register frame for the profiling-buffer owner query. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

public theorem el2Enabled_regs : Preserves (fun s : State => s.regs) (EL2Enabled ()) := by
  intro s
  rw [IsaWitness.Std.Regime.el2Enabled_run]
  exact IsaWitness.Std.Regime.el2Enabled_regs s

public theorem elUsingAArch32_regs (el : BitVec 2) :
    Preserves (fun s : State => s.regs) (ELUsingAArch32 el) :=
  fun s => congrArg Prod.fst (euB_rmte el s)

set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Exception.Iesb.el2Enabled_regs,IsaWitness.Std.Exception.Iesb.elUsingAArch32_re\
    gs" in
source_projection_frame profilingOwner_regs : ProfilingBufferOwner () using (fun s : State =>
    s.regs)

end IsaWitness.Std.Exception.Iesb
