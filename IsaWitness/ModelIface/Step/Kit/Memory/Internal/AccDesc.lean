/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part1
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# The access descriptor of a general-purpose load or store

`CreateAccDescGPR` (the "kind" of every GPR memory access) is exactly: one oracle draw of a whole
`AccessDescriptor` at choice site 769, two reads of `PSTATE` (the model reads it twice), the model's
    own sub-computations (security state, MPAM information, the
TME flag), and a pure record builder `accGPR`. Six fields of the result are the draw's (`cacheop`,
    `cachetype`,
`modop`, `opscope`, `toplevel`,
    `varange`): the model never assigns them for a GPR access, so a step theorem names them
as the draw (`Prog.choose 769 (.model .AccessDescriptor)`), never as constants.
-/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- `CreateAccDescGPR`, decomposed. Holds for every argument and every state. -/
theorem createAccDescGPR_eq (memop : MemOp) (nontemporal privileged tagchecked : Bool) :
    (CreateAccDescGPR memop nontemporal privileged tagchecked : SailM AccessDescriptor) = (do
      let D ← (Undef.model .AccessDescriptor).run (← occLabel 769)
      let _ ← readReg Register.PSTATE
      let r ← readReg Register.PSTATE
      let ss ← SecurityStateAtEL r.EL
      let mp ← GenMPAMcurEL AccessType.AccessType_GPR
      let el ← (if (!privileged) = true then pure EL0 else
                (readReg Register.PSTATE >>= fun w => pure w.EL))
      let tr ← (HaveTME () >>= fun b =>
        (if b = true then (readReg Register.TSTATE >>= fun w => pure (w.depth >b 0)) else pure
         false))
      pure (accGPR memop nontemporal tagchecked D el ss mp tr)) := by
  funext s
  simp only [CreateAccDescGPR, NewAccDesc, Undef.run, ModelGen.run_AccessDescriptor, accGPR,
             bind_assoc, pure_bind]
  rfl

end IsaWitness.Std.Mem
