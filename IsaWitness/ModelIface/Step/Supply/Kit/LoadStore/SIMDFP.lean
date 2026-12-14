/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open IsaWitness.Std.LdstKit
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.SIMDFP
theorem speSIMDFPTail_run (s : State) :
    (do
      let active ← readReg Register.SPESampleInFlight
      if active then SPESampleSIMDFPLoadStore () else pure () : SailM
          Unit) s = speSIMDFPTail.run s := by
  simp only [speSIMDFPTail, Prog.run_test]
  cases h : Register.SPESampleInFlight.get s.regs <;>
    change s.regs.bank_Bool Bank_Bool.SPESampleInFlight = _ at h
  · simp [bind, EStateM.bind, PreSail.readReg_apply, h, pure, EStateM.pure, Prog.run_done]
  · simp [bind, EStateM.bind, PreSail.readReg_apply, h, Prog.run_setRegs, Prog.run_done,
      SPESampleSIMDFPLoadStore, PreSail.writeReg_apply, speSIMDFP, speGPR,
          Register.SPESampleSubclass,
      Regs.ref_BitVec_8, regmap_set_self]

namespace VectorTransferSize
end VectorTransferSize
end IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.SIMDFP

namespace IsaWitness.Std.LdstKit
export IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.SIMDFP (speSIMDFPTail_run)
end IsaWitness.Std.LdstKit
