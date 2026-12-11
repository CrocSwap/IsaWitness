/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntrySecurityReads
import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Register frames for the exception-level and current security-state queries. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Exception.Iesb.effectiveNs_regs" in
source_projection_frame securityAt_regs : (fun (el : BitVec 2) => SecurityStateAtEL el)
  using (fun s : State => s.regs)


public theorem currentSecurity_regs : Preserves (fun s : State => s.regs) (CurrentSecurityState ()) := by
  unfold CurrentSecurityState
  exact bind_preserves _ _ _ (fun _ => rfl) fun p => securityAt_regs p.EL

end IsaWitness.Std.Exception.Iesb
