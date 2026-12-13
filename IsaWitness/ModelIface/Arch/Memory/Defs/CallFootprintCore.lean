module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.CallFootprintCore` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Memory.Internal.CallFootprintCore`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem.CallFootprintCore


/-- All `PField` locations plus `.nzcv` (the full `PSTATE` register). -/
def allPStateLocs : List Loc :=
  .nzcv :: [
    .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .EXLOCK, .pstate .PAN, .pstate .UAO,
    .pstate .DIT, .pstate .TCO, .pstate .PM, .pstate .PPEND, .pstate .BTYPE, .pstate .ZA, .pstate
        .SM,
    .pstate .ALLINT, .pstate .SS, .pstate .IL, .pstate .EL, .pstate .nRW, .pstate .SP, .pstate .Q,
    .pstate .GE, .pstate .SSBS, .pstate .IT, .pstate .J, .pstate .T, .pstate .E, .pstate .M
  ]

def allPStateIn (ws : List Loc) : Bool := allPStateLocs.all (fun l => ws.contains l)

/-- All 32 Z vector locations (also overlaps all `vlow` locations). -/
def allZLocs : List Loc := (List.finRange 32).map Loc.z

def allZIn (ws : List Loc) : Bool := allZLocs.all (fun l => ws.contains l)

/-- All 16 P predicate locations. -/
def allPLocs : List Loc := (List.finRange 16).map Loc.p

def allPIn (ws : List Loc) : Bool := allPLocs.all (fun l => ws.contains l)

/-- All 31 GPR locations. -/
def allGprLocs : List Loc := (List.finRange 31).map Loc.gpr

end IsaWitness.Std.Mem.CallFootprintCore
