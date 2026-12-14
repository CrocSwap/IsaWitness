/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.FinishFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Finish
open IsaWitness.Std.UserView
open IsaWitness.ModelIface.Decode.FormsStep
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hExec : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
variable [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
variable [hZ : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

def Returns (p : Prog) (s : State) : Prop :=
  ∃ t, p.run s = .ok () t ∧ t.regs.Branchtypetaken = s.regs.Branchtypetaken ∧
    t.regs.BTypeNext = s.regs.BTypeNext ∧ (CycleExecReady s → CycleExecReady t)

theorem cntb (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State) :
    Returns (SveCntb.finish imm4 pattern rd) s := by
  obtain ⟨t, ok, eq⟩ := cntb_finish_returns imm4 pattern rd s
  refine ⟨t, ok, ?_, ?_, fun h =>
    hDA.cycleExecReady_sameRegs (s := {s with regs := _}) eq (gpr s h rd _)⟩
  all_goals rw [eq]; unfold Forms.AddSubShift.writeX64; split <;> rfl

theorem dup (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State) :
    Returns (Dup.finish d vl w rn) s := by
  obtain ⟨t, v, ok, eq⟩ := dup_finish_returns d vl w rn s
  refine ⟨t, ok, ?_, ?_, fun h =>
    hDA.cycleExecReady_sameRegs (s := {s with regs := _}) eq (vector s h d v)⟩
  all_goals rw [eq]; rfl

theorem ptrue (pd : Fin 16) (vl w : Nat) (pat : BitVec 5) (s : State) :
    Returns (Ptrue.finish pd vl w pat) s := by
  obtain ⟨t, v, ok, eq, bt, next, _⟩ := ptrue_finish_returns pd vl w pat s
  exact ⟨t, ok, bt, next, fun h =>
    hDA.cycleExecReady_sameRegs (s := {s with regs := _}) eq (pred s h pd v)⟩

theorem whilelo (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State) :
    Returns (Whilelo.finish pd vl w r rn rm) s := by
  obtain ⟨t, f, v, ok, eq, bt, next⟩ := whilelo_finish_returns pd vl w r rn rm s
  exact ⟨t, ok, bt, next, fun h =>
    hDA.cycleExecReady_sameRegs (s := {s with regs := _}) eq (pred _ (nzcv s h f) pd v)⟩

end IsaWitness.Std.SveV1.Finish
