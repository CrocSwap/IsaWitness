/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.AbortSyndromeRuns`
that ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000
/-- A fault record as the EL0 stage-1 translation (or alignment check) produces it. -/
structure TranslationFaultShape (f : FaultRecord) : Prop where
  code : f.statuscode = .Fault_Translation ∨ f.statuscode = .Fault_AddressSize ∨
    f.statuscode = .Fault_AccessFlag ∨ f.statuscode = .Fault_Permission ∨ f.statuscode =
        .Fault_Alignment
  level0 : 0 ≤ f.level
  level3 : f.level ≤ 3
  stage1 : f.secondstage = false
  noGpc : f.gpcf.gpf = .GPCF_None
  notLs64 : f.access.ls64 = false

end IsaWitness.Std.Exception
