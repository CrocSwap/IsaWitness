/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-! # LOAD/STORE kit: register offset

`execute_aarch64_instrs_memory_single_general_register` is `ExtendReg m ext shift 64` followed by the shared body
(`reg_eq`) at draw sites 4546/4547. `ExtendReg` reads `X[m]`
    (XZR for 31) and draws its two overwritten sites
(`AddSubExtend.extendReg_run`); the rest is `loadProg`/`storeProg` with no writeback. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.AddSubExtend (regValue extendSites extendReg_run)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- The model's UNDEF branch. -/
@[expose]
def regUndefM : SailM Unit := do
  (__ArmCertEndOfDecode ())
  (sailThrow ((.Error_Undefined ())) : SailM Unit)

/-- The model's end of decode then the execute. -/
@[expose]
def regOkM (m : SailM Unit) : SailM Unit := do
  (__ArmCertEndOfDecode ())
  m

end

end IsaWitness.Std.LdstKit

