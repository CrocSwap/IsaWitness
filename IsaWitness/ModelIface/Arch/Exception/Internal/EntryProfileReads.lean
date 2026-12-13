/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileBuffer
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! Register frames for statistical-profiling eligibility. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Exception.Iesb.securityAt_regs,IsaWitness.Std.Exception.Iesb.el2Enabled_regs,Isa\
      Witness.Std.Exception.Iesb.profilingOwner_regs,IsaWitness.Std.Exception.Iesb.profilingBuffer\
      _regs" in
source_projection_frame profilingAt_regs : (fun (el : BitVec 2) =>
    StatisticalProfilingEnabled__1 el)
  using (fun s : State => s.regs)


public theorem profilingEnabled_regs : Preserves (fun s : State => s.regs)
    (StatisticalProfilingEnabled ()) := by
  unfold StatisticalProfilingEnabled
  exact bind_preserves _ _ _ (fun _ => rfl) fun p => profilingAt_regs p.EL

end IsaWitness.Std.Exception.Iesb
