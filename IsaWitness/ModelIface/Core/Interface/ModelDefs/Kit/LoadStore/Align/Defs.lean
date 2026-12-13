/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.LoadStore.Align.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- The EL0 stage 1 regime: EL2 in a host, else EL1 (EL3 would need AArch32 EL3). -/
def regime0 (r : Regs) : BitVec 2 := if hostAt r then EL2 else EL1

def regime0Sites (r : Regs) : List Nat := (if hasEL3 r then [490, 487, 488] else []) ++ hostSites r

/-- The SCTLR the EL0 regime uses. -/
def sctlr0 (r : Regs) : BitVec 64 := if hostAt r then Register.SCTLR_EL2.get r else
    Register.SCTLR_EL1.get r

/-- The SP alignment check fails: SCTLR.SA0 of the EL0 regime set and SP not 16-byte aligned. -/
def spBad (r : Regs) : Bool :=
  _get_SCTLRType_SA0 (sctlr0 r) != 0#1 && r.SP_EL0 != Align_bits r.SP_EL0 16

/-- The state after the check's draws: 1352, the regime's sites, then the SCTLR read's 667. -/
def spCheckState (s : State) : State := bumpState 667 (skipState (regime0Sites s.regs) (bumpState
    1352 s))

/-- `CheckSPAlignment` at EL0, then `k`. -/
def spCheckProg (k : Prog) : Prog :=
  .bump 1352 <| .skip (fun r => regime0Sites r ++ [667]) <|
    .test (fun s => spBad s.regs) (.call (fun _ => .exc .spAlignmentFault) (fun _ => k)) k

end IsaWitness.Std.LdstKit
