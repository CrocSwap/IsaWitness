/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Supply.Model.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part1
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamASIMD.Facts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open IsaWitness.Std.Mem
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Kit.Memory.Internal.AccDescASIMD
open IsaWitness.ModelIface.Step.Supply.ModelDefs
set_option maxRecDepth 4096 in
theorem noStreamingTagSuppression :
    __IMPDEF_boolean "No tag checking of SIMD&FP loads and stores in Streaming SVE mode" =
      (pure false : SailM Bool) := rfl

theorem createAccDescASIMD_eq (memop : MemOp) (nontemporal tagchecked : Bool) :
    CreateAccDescASIMD memop nontemporal tagchecked = asimdDescriptorModel memop nontemporal
        tagchecked id :=
      by
  simp only [CreateAccDescASIMD, asimdDescriptorModel, id, NewAccDesc, Undef.run,
             ModelGen.run_AccessDescriptor, accASIMD, accGPR,
    bind_assoc, pure_bind, noStreamingTagSuppression, ite_self]
  rfl

theorem streamingModel_run (s : State) : InStreamingMode () s = .ok (streaming s.regs) s := by
  cases h : featureAt s.regs .FEAT_SME <;>
    simp only [InStreamingMode, HaveSME, feature_run, h, Bind.bind, EStateM.bind,
      PreSail.readReg_apply, pstate_get, streaming, Bool.false_eq_true,
      Bool.true_eq, Bool.false_and, Bool.true_and, ↓reduceIte] <;> rfl

theorem asimdDescriptorModel_run (memop : MemOp) (nontemporal tagchecked : Bool)
    (adjust : AccessDescriptor → AccessDescriptor) (s : State) (ready : MemReady s) :
    asimdDescriptorModel memop nontemporal tagchecked adjust s =
      .ok (adjust (accASIMD0 memop nontemporal tagchecked (adDraw s) s.regs))
        (skipState (accVectorSites s.regs) (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (security0Sites s.regs) s1
  let t2 := skipState (mpamASIMD0Sites s.regs) t1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  have ht2 : t2.regs = s.regs := by simp [t2, ht1, skipState_regs]
  have mpam : GenMPAMcurEL .AccessType_ASIMD t1 = .ok (mpamASIMD0 s.regs) t2 := by
    unfold GenMPAMcurEL
    refine (bind_okS (x := readReg Register.PSTATE) (a := t1.regs.PSTATE) (s' := t1) rfl).trans ?_
    rw [ht1, ready.el0]
    exact IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamASIMD.Facts.genMpamASIMD_run
      s.regs ready.noAArch32Above ready.aa64el0 t1 ht1
      ready.securityEncoding ready.nRW
  unfold asimdDescriptorModel
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (securityStateAtEL_run' _ ready.el0 s1 ready.noAArch32Above
    ready.securityEncoding)).trans ?_
  refine (bind_okS mpam).trans ?_
  refine (bind_okS (show InStreamingMode () t2 = .ok (streaming s.regs) t2 by
    rw [streamingModel_run, ht2])).trans ?_
  refine (bind_okS (a := tmeFlag s.regs) (s' := t2) ?_).trans ?_
  · refine (bind_okS (show HaveTME () t2 = .ok (featureAt s.regs .FEAT_TME) t2 by
      rw [HaveTME, feature_run, ht2])).trans ?_
    cases h : featureAt s.regs .FEAT_TME <;>
      simp [tmeFlag, h, bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, ht2]
  simp only [accVectorSites, skipState_append]
  rfl

theorem createAccDescASIMD_run (memop : MemOp) (nontemporal tagchecked : Bool)
    (s : State) (ready : MemReady s) :
    CreateAccDescASIMD memop nontemporal tagchecked s =
      .ok (accASIMD0 memop nontemporal tagchecked (adDraw s) s.regs)
        (skipState (accVectorSites s.regs) (bumpState 769 s)) := by
  rw [createAccDescASIMD_eq]
  exact asimdDescriptorModel_run memop nontemporal tagchecked id s ready

end IsaWitness.ModelIface.Step.Supply.Kit.Memory.Internal.AccDescASIMD

namespace IsaWitness.Std.Mem
export IsaWitness.ModelIface.Step.Supply.Kit.Memory.Internal.AccDescASIMD (noStreamingTagSuppression
  createAccDescASIMD_eq streamingModel_run asimdDescriptorModel_run createAccDescASIMD_run)
end IsaWitness.Std.Mem
