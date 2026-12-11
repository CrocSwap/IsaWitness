module
public import IsaWitness.Std.Arch.Exception.Internal.AbtP
public import IsaWitness.Std.Arch.Debug.Defs.Off.Base

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.AbortSyndromeRuns` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.AbortSyndromeRuns`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Debug.Off

namespace IsaWitness.Std.Exception
set_option maxRecDepth 100000

/-- A fault record as the EL0 stage-1 translation (or alignment check) produces it. -/
structure TranslationFaultShape (f : FaultRecord) : Prop where
  code : f.statuscode = .Fault_Translation ∨ f.statuscode = .Fault_AddressSize ∨
    f.statuscode = .Fault_AccessFlag ∨ f.statuscode = .Fault_Permission ∨ f.statuscode = .Fault_Alignment
  level0 : 0 ≤ f.level
  level3 : f.level ≤ 3
  stage1 : f.secondstage = false
  noGpc : f.gpcf.gpf = .GPCF_None
  notLs64 : f.access.ls64 = false

end IsaWitness.Std.Exception
