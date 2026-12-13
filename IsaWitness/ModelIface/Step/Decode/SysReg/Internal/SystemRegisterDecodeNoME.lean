/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.ControlBttCatalogue
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemControlNoME
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Architectural system-register and maintenance execution after a successful access check. -/
structure SystemRegisterNoMEScope (context registerReady : State → Prop)
    (systemReady : Sys.Fields → State → Prop) : Prop where
  read : ∀ (x : Mrs.Fields) (s : State), UserReady Mrs.form s → Debug.Off s →
    ThisInstrA64 s.regs → context s → registerReady s →
    let atAccess := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
    NoME (Mrs.execute x) atAccess ∧ NoSee (Mrs.execute x atAccess)
  write : ∀ (x : Msr.Fields) (s : State), UserReady Msr.form s → Debug.Off s →
    ThisInstrA64 s.regs → context s → registerReady s →
    let atAccess := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
    NoME (Msr.execute x) atAccess ∧ NoSee (Msr.execute x atAccess)
  maintenance : ∀ (x : Sys.Fields) (s : State), UserReady Sys.form s → Debug.Off s →
    ThisInstrA64 s.regs → context s → systemReady x s →
    let atAccess := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
    NoME (Sys.execute x) atAccess ∧ NoSee (Sys.execute x atAccess)

/-- System register NoME uses the same decoder selection with operand-specific execution backing. -/
@[expose] def systemRegisterNoMEBranchForms {context : State → Prop}
    (bti : BranchBtiScope context) (access : BranchSystemAccessScope context)
    (registerReady : State → Prop) (systemReady : Sys.Fields → State → Prop) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Mrs.form Mrs.encode (fun _ s => registerReady s)
    (fun _ _ x s ready step latch cfg _ =>
      mrs_btt x s ready step (bti [] s ready step.off latch cfg) (access.mrs x s cfg)),
  scopedBranchForm Msr.form Msr.encode (fun _ s => registerReady s)
    (fun _ _ x s ready step latch cfg _ =>
      msr_btt x s ready step (bti [] s ready step.off latch cfg) (access.msr x s cfg)),
  scopedBranchForm Sys.form Sys.encode systemReady
    (fun _ _ x s ready step latch cfg _ =>
      sys_btt x s ready step (bti [] s ready step.off latch cfg) (access.sys x s cfg))
]

theorem systemRegisterNoMEForms_noModelError {context registerReady : State → Prop}
    {systemReady : Sys.Fields → State → Prop} (bti : BranchBtiScope context)
    (access : BranchSystemAccessScope context)
        (execution : SystemRegisterNoMEScope context registerReady systemReady) :
    ∀ row ∈ systemRegisterNoMEBranchForms bti access registerReady systemReady, row.NoModelError :=
      by
  unfold systemRegisterNoMEBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    let atAccess : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
    have returned : Mrs.access x atAccess = .ok () atAccess := access.mrs x s cfg
    have checked : NoME (Mrs.access x) atAccess ∧ NoSee (Mrs.access x atAccess) :=
      ⟨noME_of_ok returned, by rw [returned]; trivial⟩
    refine mrs_noME (real := real) x s ready off (bti [] s ready off latch cfg) checked ?_
    change ∀ after, Mrs.access x atAccess = .ok () after →
      NoME (Mrs.execute x) after ∧ NoSee (Mrs.execute x after)
    intro after result
    rw [returned] at result
    cases result
    exact execution.read x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
    let body := fun y : Msr.Fields => (do Msr.access y; Msr.execute y : SailM Unit)
    have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Msr.encode x) : SailM Unit) s =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) after :=
          Msr.decode_eq real x _ s ready
    have result : body x after = Msr.execute x after := Regime.bind_okS (access.msr x s cfg)
    exact noME_a64_bti_at (body := body) (sites := []) x s ready off dispatch
      (outcomes_of_eq result (execution.write x s ready off latch cfg backing))
      ((takenBtiEdge_iff after).1 (bti [] s ready off latch cfg))) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    let atAccess : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
    have returned : Sys.access x atAccess = .ok () atAccess := access.sys x s cfg
    have checked : NoME (Sys.access x) atAccess ∧ NoSee (Sys.access x atAccess) :=
      ⟨noME_of_ok returned, by rw [returned]; trivial⟩
    refine sys_noME (real := real) x s ready off (bti [] s ready off latch cfg) checked ?_
    change ∀ after, Sys.access x atAccess = .ok () after →
      NoME (Sys.execute x) after ∧ NoSee (Sys.execute x after)
    intro after result
    rw [returned] at result
    cases result
    exact execution.maintenance x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
