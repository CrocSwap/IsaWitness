/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Defs.CallFootprintCore` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem.CallFootprintCore
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- Projection keeping every register location disjoint from `ws`. -/
def outside (ws : List Loc) (s : State) : { l : Loc // ∀ w ∈ ws, w.overlaps l = false } → Regs :=
  fun l => l.val.copy s.regs default

/-- All `PField` locations plus `.nzcv` (the full `PSTATE` register). -/
def allPStateLocs : List Loc :=
  .nzcv :: [
    .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .EXLOCK, .pstate .PAN, .pstate .UAO,
    .pstate .DIT, .pstate .TCO, .pstate .PM, .pstate .PPEND, .pstate .BTYPE, .pstate .ZA, .pstate
        .SM,
    .pstate .ALLINT, .pstate .SS, .pstate .IL, .pstate .EL, .pstate .nRW, .pstate .SP, .pstate .Q,
    .pstate .GE, .pstate .SSBS, .pstate .IT, .pstate .J, .pstate .T, .pstate .E, .pstate .M
  ]

end IsaWitness.Std.Mem.CallFootprintCore
