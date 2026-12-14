/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Read
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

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

variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hAlign : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
open LdstKit ReadyBtiStep

theorem readBase_run (rn : BitVec 5) (s : State) (cfg : ExecutionConfig s.regs) :
    modelReadBase rn s = .ok (base rn s.regs) s := by
  by_cases h : rn.toNat = 31
  · simp [modelReadBase, base, h, hSp.sp_read_el0 s cfg.el0]
  · simp [modelReadBase, base, h, hGpr.x_read64_total_spec _ _ rn.isLt]

private theorem check {α : Type} (s : State) (cfg : ExecutionConfig s.regs)
    (m : SailM α) (k : α → SailM Unit) (p : Prog)
    (h : ∀ t : State, t.regs = s.regs → (m >>= k) t = p.run t) :
    ((CheckSPAlignment () >>= fun _ => m) >>= k) s = (spCheckProg p).run s := by
  rw [bind_assoc]
  apply hAlign.spCheckProg_run p _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  apply h
  simp [spCheckState, hRun.skipState_regs, hReg.bump_regs]

theorem base_run {α : Type} (rn : BitVec 5) (active : Bool) (idle : α) (fetch : SailM α)
    (k : α → SailM Unit) (a b : Prog) (s : State) (cfg : ExecutionConfig s.regs)
    (none : ∀ t : State, t.regs = s.regs → k idle t = a.run t)
    (some : ∀ t : State, t.regs = s.regs → (fetch >>= k) t = b.run t) :
    (modelBase rn active idle fetch >>= k) s = (selectBase rn active a b).run s := by
  cases active <;> cases h : rn.toNat == 31 <;> simp only [modelBase, selectBase, h,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, pure_bind]
  · exact none s rfl
  · let t := bumpState 514 s
    obtain ⟨v,hv⟩ := hDraw.undef_pure .bool trivial (nextLabel 514 s) t
    simp only [Undef.run, t] at hv
    cases v <;> simp only [ConstrainUnpredictableBool, bind, EStateM.bind, hRun.occLabel_run,
      hProg.run_choose, Undef.run, hv, Bool.false_eq_true, ite_false, ite_true, pure, EStateM.pure]
    · exact none t rfl
    · exact check t cfg (pure idle) k a (fun u hu => none u hu)
  · exact some s rfl
  · exact check s cfg fetch k b some

end IsaWitness.Std.SveV1.Bytes
