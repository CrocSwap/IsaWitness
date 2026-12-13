/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEncoding
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Step.UserView.ReleaseSetupFrameDefs
import IsaWitness.ModelIface.Step.UserView.ReleaseSetupFrameDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.CycleExecuteFrames
namespace IsaWitness.Std.UserView

private theorem setup_pmu {α : Sort _} {p : Regs → α} (stable : SetupStable p) {s t : State}
    (h : StepReady s) (ev : BitVec 16) (actual : PMUEvent ev s = .ok () t) : p t.regs = p s.regs :=
      by
  obtain ⟨t', result, _, _, _, _, regs⟩ := Debug.Off.pmu_quiet s h.off h.user ev
  rw [actual] at result
  cases result
  have debug := success_projection readinessDebug _ (pmu_readinessDebug ev) s t () actual
  have patched := ambientPatch regs (congrArg Prod.fst debug) (congrArg (fun q => q.2.1) debug)
    (congrArg (fun q => q.2.2) debug)
  exact (congrArg p patched).symm.trans (stable.quiet _ _)

private theorem setup_spe {α : Sort _} {p : Regs → α} (stable : SetupStable p) {s t : State}
    (h : StepReady s) (actual : SPEPreExecution () s = .ok () t) : p t.regs = p s.regs := by
  obtain ⟨t', result, _, _, _, _, regs⟩ := Debug.Off.spePre_quiet s h.off
  rw [actual] at result
  cases result
  have debug := success_projection readinessDebug _ (spePre_readinessDebug ()) s t () actual
  have patched := ambientPatch regs (congrArg Prod.fst debug) (congrArg (fun q => q.2.1) debug)
    (congrArg (fun q => q.2.2) debug)
  exact (congrArg p patched).symm.trans (stable.quiet _ _)

theorem userMid_stable {α : Sort _} {p : Regs → α} (stable : SetupStable p)
    (s : State) (enc : __InstrEnc) (w : BitVec 32) (step : StepReady s) {t : State}
    (actual : userMid enc w s = .ok () t) : p t.regs = p s.regs := by
  have emulator : __CheckForEmulatorTermination enc w s = .ok () s := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s = .ok
        none s :=
      by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
      rw [show Register.__emulator_termination_opcode.get s.regs = none from step.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, pmu, ha⟩ := pmu_ready s step PMU_EVENT_INST_SPEC
  obtain ⟨c, b, cond, hb, regsB⟩ := defaultCond_ready (midFlags a) enc (midFlags_ready a ha)
  unfold userMid at actual
  simp only [bind, EStateM.bind, emulator, pmu] at actual
  change (((__DefaultCond enc) >>= fun cc =>
    __SetThisInstrDetails enc w cc >>= fun _ => SPEPreExecution ()) (midFlags a)) = _ at actual
  simp only [bind, EStateM.bind, cond] at actual
  have details : __SetThisInstrDetails enc w c b = .ok () (recordInstr b enc w c) := rfl
  rw [details] at actual
  exact (setup_spe stable (recordInstr_ready b enc w c hb) actual).trans
    ((stable.record ..).trans
     ((congrArg p regsB).trans ((stable.flags a).trans (setup_pmu stable step _ pmu))))

theorem fetchMid_stable {α : Sort _} {p : Regs → α} (stable : SetupStable p)
    (s : State) (w : BitVec 32) (h : StepReady s) (scope : FetchScope s)
    (view : fetchWord? s s.regs._PC = some w) {fetched decoder : State}
    (got : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64,w) fetched)
    (mid : userMid .__A64 w fetched = .ok () decoder) : p decoder.regs = p s.regs := by
  obtain ⟨t, _, _, _, actual, _, _, regs, _⟩ := fetchProducer s scope w view
  rw [got] at actual
  cases actual
  have ready := CycleReads.stepReady_same_regs regs (fetchRegs_ready s s.regs._PC h)
  exact (userMid_stable stable fetched _ w ready mid).trans
      ((congrArg p regs).trans (stable.fetch _ _))

end IsaWitness.Std.UserView
end
