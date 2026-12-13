/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Reads
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 8192

omit hMF in
/-- The target SCTLR bank for entry to EL3. -/
def entrySctlr3 (s : State) := Register.SCTLR_EL3.get s.regs

source_success_projection_frame mz_sctlr3 :
  (fun (el : BitVec 2) => MaybeZeroSVEUppers el) using entrySctlr3

source_success_projection_frame vo_sctlr3 :
  (fun (el : BitVec 2) (off : Int) => voBlock el off) using entrySctlr3

source_success_projection_frame spsr_sctlr3 :
  (fun (el : BitVec 2) (rec : ExceptionRecord) => spsrBlock el rec) using entrySctlr3

source_success_projection_frame seg4pre_sctlr3 :
  (fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int) =>
    seg4pre el rec ret vo) using entrySctlr3

source_success_projection_frame seg4pre_pst :
  (fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int) =>
    seg4pre el rec ret vo) using pst

source_success_projection_frame spsr_pst :
  (fun (el : BitVec 2) (rec : ExceptionRecord) => spsrBlock el rec) using pst

source_success_projection_frame head5_sctlr3 :
  (fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off vo : Int) (spsr : BitVec
      64) =>
    head5 el rec ret off false false vo spsr) using entrySctlr3

end IsaWitness.Std.Exception
