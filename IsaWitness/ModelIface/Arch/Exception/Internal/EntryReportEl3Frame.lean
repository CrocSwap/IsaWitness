/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
public import IsaWitness.ModelIface.Arch.Exception.Internal.ReportAt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.Entry
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem reportDisj : (reportFootprint 3#2).Pairwise Disj := by unfold Disj; decide

public theorem report_write3 (k : Bank_BitVec_64) (v : BitVec 64) (hk : Loc.bBitVec_64 k ∈
    reportFootprint 3#2) :
    Preserves (fun s : State => (reportFootprint 3#2).restore default s.regs)
      (writeReg (Regs.ref_BitVec_64 k) v : SailM Unit) :=
  write_b64_frame reportDisj k v hk

public theorem esr_frame3 (v : BitVec 64) :
    Preserves (fun s : State => (reportFootprint 3#2).restore default s.regs) (esrSetAt3 v) :=
  report_write3 .ESR_EL3 _ (by decide)

public theorem far_frame3 (v : BitVec 64) :
    Preserves (fun s : State => (reportFootprint 3#2).restore default s.regs) (farSetAt3 v) :=
  report_write3 .FAR_EL3 _ (by decide)

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Exception.Iesb.esr_frame3,IsaWitness.Std.Exception.Iesb.far_frame3,IsaWitness.St\
      d.Exception.Iesb.report_write3" in
set_option isawitness.sourceFrame.writeTactic
    "exact IsaWitness.Std.Exception.Iesb.report_write3 _ _ (by decide) _" in
source_projection_frame report_frame3 : fun (e : ExceptionRecord) => reportAt3 e
  using (fun s : State => (reportFootprint 3#2).restore default s.regs)

end IsaWitness.Std.Exception.Iesb
