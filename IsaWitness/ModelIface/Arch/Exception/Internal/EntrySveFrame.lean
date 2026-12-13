/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.SveRestore
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

omit hMF in
private def zpBlank (s : State) : Regs :=
  { s.regs with _Z := default, _P := default, _FFR := default, _ZA := default }
source_projection_frame mz_blank : fun (el : BitVec 2) => MaybeZeroSVEUppers el using zpBlank

theorem mz_sve (el : BitVec 2) : Preserves (fun s : State => sveFp.restore default s.regs)
    (MaybeZeroSVEUppers el) := by
  intro s
  have h := mz_blank el s
  simp only [restore_sve]
  simp only [zpBlank] at h
  exact congrArg (fun r : Regs =>
    { r with _Z := (default : Regs)._Z, _P := (default : Regs)._P,
             _FFR := (default : Regs)._FFR, _ZA := (default : Regs)._ZA }) h

end IsaWitness.Std.Exception
