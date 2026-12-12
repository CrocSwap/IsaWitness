/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Base.Draw

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open LdstKit ReadyBtiStep

theorem readBase_run (rn : BitVec 5) (s : State) (cfg : ExecutionConfig s.regs) :
    modelReadBase rn s = .ok (base rn s.regs) s := by
  by_cases h : rn.toNat = 31
  · simp [modelReadBase, base, h, Regs.sp_read_el0 s cfg.el0]
  · simp [modelReadBase, base, h, Regs.x_read64_total_spec _ _ rn.isLt]

private theorem check {α : Type} (s : State) (cfg : ExecutionConfig s.regs)
    (m : SailM α) (k : α → SailM Unit) (p : Prog)
    (h : ∀ t : State, t.regs = s.regs → (m >>= k) t = p.run t) :
    ((CheckSPAlignment () >>= fun _ => m) >>= k) s = (spCheckProg p).run s := by
  rw [bind_assoc]
  apply spCheckProg_run p _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  apply h
  simp [spCheckState, skipState_regs, Regime.bump_regs]

theorem base_run {α : Type} (rn : BitVec 5) (active : Bool) (idle : α) (fetch : SailM α)
    (k : α → SailM Unit) (a b : Prog) (s : State) (cfg : ExecutionConfig s.regs)
    (none : ∀ t : State, t.regs = s.regs → k idle t = a.run t)
    (some : ∀ t : State, t.regs = s.regs → (fetch >>= k) t = b.run t) :
    (modelBase rn active idle fetch >>= k) s = (selectBase rn active a b).run s := by
  cases active <;> cases h : rn.toNat == 31 <;> simp only [modelBase, selectBase, h,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, pure_bind]
  · exact none s rfl
  · let t := bumpState 514 s
    obtain ⟨v,hv⟩ := undef_pure .bool trivial (nextLabel 514 s) t
    simp only [Undef.run, t] at hv
    cases v <;> simp only [ConstrainUnpredictableBool, bind, EStateM.bind, occLabel_run,
      Prog.run_choose, Undef.run, hv, Bool.false_eq_true, ite_false, ite_true, pure, EStateM.pure]
    · exact none t rfl
    · exact check t cfg (pure idle) k a (fun u hu => none u hu)
  · exact some s rfl
  · exact check s cfg fetch k b some

end IsaWitness.Std.Forms.Sve.Bytes
end
