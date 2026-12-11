/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Forms.System.IsbBody.Defs
import all IsaWitness.Std.Forms.System.IsbBody.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std
namespace IsaWitness.Std.Forms.System.IsbBody

set_option autoImplicit false
set_option maxRecDepth 8192

theorem prog_reads : prog.Reads reads := by
  have speReads : (spe .done).Reads reads :=
    .test (fun _ _ a => FeatureGate.feature_agree .FEAT_SPE a (by decide))
      (.call (fun _ _ a => congrArg (fun pc => Call.profile (.speOnIsb pc)) (agree_PC a (by decide)))
        (fun _ => .done)) .done
  refine .call (fun _ _ _ => rfl) (fun _ => .test ?_ (.call ?_ (fun _ => speReads)) speReads)
  · intro s t a
    have feature := FeatureGate.feature_agree .FEAT_BRBE a (by decide)
    have flag := congrArg (Register.__isb_is_branch.get) (a (.bBool .__isb_is_branch) (by decide))
    change Register.__isb_is_branch.get s.regs = Register.__isb_is_branch.get t.regs at flag
    simp only [recordBranch, feature, flag]
  · intro s t a
    simp only [branchRecord, agree_PC a (by decide : Loc.field ._PC ∈ reads)]

private noncomputable def speModel : SailM Unit := do
  let available ← HaveStatisticalProfiling ()
  if available then
    let pc ← PC_read ()
    (Call.profile (.speOnIsb pc)).run
  else pure ()

private theorem spe_run (s : State) : (spe .done).run s = speModel s := by
  cases hf : featureAt s.regs .FEAT_SPE
  · simp only [spe, speModel, Prog.run_test, HaveStatisticalProfiling, feature_run, hf, bind,
      EStateM.bind, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [spe, speModel, Prog.run_test, HaveStatisticalProfiling, feature_run, hf, bind,
      EStateM.bind, ↓reduceIte, Prog.run_call, Prog.run_done, speRecord, PC_read, PreSail.readReg_apply, pc_get]
    cases h : (Call.profile (.speOnIsb s.regs._PC)).run s <;> rfl

private noncomputable def recordsModel : SailM Unit := do
  let record ← (do
    if (← HaveBRBExt ()) then (do readReg Register.__isb_is_branch) else pure false : SailM Bool)
  if record then
    let pc ← PC_read ()
    (Call.profile (.brbeBranch .BranchType_DIR false (BitVec.addInt pc 4))).run
  else pure ()
  speModel

private theorem records_run (s : State) :
    (Prog.test recordBranch (.call branchRecord (fun _ => spe .done)) (spe .done)).run s =
      recordsModel s := by
  have flag : readReg Register.__isb_is_branch s = .ok (Register.__isb_is_branch.get s.regs) s := rfl
  cases hf : featureAt s.regs .FEAT_BRBE <;> cases hg : Register.__isb_is_branch.get s.regs <;>
    simp only [Prog.run_test, recordBranch, recordsModel, HaveBRBExt, feature_run, hf, hg, flag,
      bind, EStateM.bind, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure,
      Prog.run_call, branchRecord, PC_read, PreSail.readReg_apply, pc_get, spe_run]
  case true.true =>
    cases run : (Call.profile (.brbeBranch .BranchType_DIR false (BitVec.addInt s.regs._PC 4))).run s <;> rfl

private theorem model_eq : execute_aarch64_instrs_system_barriers_isb () =
    ((Call.barrier (.Barrier_ISB ())).run >>= fun _ => recordsModel) := by
  unfold execute_aarch64_instrs_system_barriers_isb recordsModel speModel InstructionSynchronizationBarrier
    BRBEISB SPEISB
  have imp : BRBEBranchOnISB () = readReg Register.__isb_is_branch := by funext s; rfl
  rw [imp]
  simp only [Call.run, ProfOp.run, bind_assoc]

theorem prog_run (s : State) :
    prog.run s = execute_aarch64_instrs_system_barriers_isb () s := by
  simp only [prog, model_eq, Prog.run_call, records_run, bind, EStateM.bind] <;> rfl

end IsaWitness.Std.Forms.System.IsbBody
