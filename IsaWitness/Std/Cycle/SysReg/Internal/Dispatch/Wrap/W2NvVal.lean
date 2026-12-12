module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken

/-! DISPRES-90 W2 (surge-stageb): a value-tracking SailME bind rule, and the value of
`AArch64_CheckNVCondsIfCurrentEL` off `crn = 4` (its result is `is_reg_current_el && _`, and `is_reg_current_el`
needs `crn = 4`). The read wrapper's post-`AutoGen` NV fix-up `X_set t (.. 3 2 0b10)` is then dead for `crn ≠ 4`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- Bind a lifted call whose every `ok` result satisfies `P`; the continuation may assume `P`. -/
theorem ge_val_bind {Pre Mid Is Iw E : State → Prop} {ε α β : Type} {m : SailM α} {k : α → SailME ε β}
    (P : α → Prop) (hm : G Pre Mid Iw E m) (hv : ∀ s t a, m s = .ok a t → P a)
    (hk : ∀ a, P a → GE Mid Is Iw E (k a)) : GE Pre Is Iw E ((monadLift m : SailME ε α) >>= k) := fun s hs => by
  have h0 := hm s hs
  show RunOK2E Is Iw E (EStateM.bind (EStateM.map Except.ok m) (ExceptT.bindCont k) s)
  simp only [EStateM.bind, EStateM.map]
  generalize hr : m s = r at h0 ⊢
  rcases r with ⟨a, t⟩ | ⟨e, t⟩
  · exact hk a (hv s t a hr) t h0
  · cases e <;> exact h0

/-- Off `crn = 4`, every `ok` result of `AArch64_CheckNVCondsIfCurrentEL` is `false`. -/
theorem checkNV_val {op0 op1 crn crm op2 : Int} (h : (crn == 4) = false) :
    ∀ s t a, AArch64_CheckNVCondsIfCurrentEL op0 op1 crn crm op2 s = .ok a t → a = false := by
  intro s t a hr
  unfold AArch64_CheckNVCondsIfCurrentEL at hr
  simp only [h, Bool.and_false, Bool.false_and] at hr
  revert hr
  simp only [bind, EStateM.bind, pure, EStateM.pure]
  split <;> intro hr <;> cases hr <;> rfl


/-- `ge_val_bind` for a call whose every `ok` result is `false`. -/
theorem ge_false_bind {Pre Mid Is Iw E : State → Prop} {ε β : Type} {m : SailM Bool} {k : Bool → SailME ε β}
    (hm : G Pre Mid Iw E m) (hv : ∀ s t a, m s = .ok a t → a = false) (hk : GE Mid Is Iw E (k false)) :
    GE Pre Is Iw E ((monadLift m : SailME ε Bool) >>= k) :=
  ge_val_bind (fun a => a = false) hm hv fun a ha => ha ▸ hk


/-- `ge_false_bind` for an `ExceptT.lift` call. -/
theorem ge_false_bind_lift {Pre Mid Is Iw E : State → Prop} {ε β : Type} {m : SailM Bool} {k : Bool → SailME ε β}
    (hm : G Pre Mid Iw E m) (hv : ∀ s t a, m s = .ok a t → a = false) (hk : GE Mid Is Iw E (k false)) :
    GE Pre Is Iw E ((ExceptT.lift m : SailME ε Bool) >>= k) :=
  ge_false_bind hm hv hk


/-- `ge_false_bind` for a `liftM` call (the read wrapper's form). -/
theorem ge_false_bind_liftM {Pre Mid Is Iw E : State → Prop} {ε β : Type} {m : SailM Bool} {k : Bool → SailME ε β}
    (hm : G Pre Mid Iw E m) (hv : ∀ s t a, m s = .ok a t → a = false) (hk : GE Mid Is Iw E (k false)) :
    GE Pre Is Iw E ((liftM m : SailME ε Bool) >>= k) :=
  ge_false_bind hm hv hk


/-- Weak-mode summary of `AArch64_CheckNVCondsIfCurrentEL` (generator call-site form): it only reads registers
(`FEAT_NV`, `PSTATE`, `EL2Enabled`, `HCR_EL2`). -/
theorem okW.ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL {W : Footprint} {sX : State} (_hFp : WriteFpOK W)
    (_ha64 : sX.regs.PSTATE.nRW = 0#1) (op0 op1 crn crm op2 : Int) :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (_root_.ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL op0 op1 crn crm op2) := by
  apply g_of_pw
  unfold _root_.ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL HaveNVExt IsFeatureImplemented
  iterate 30 (all_goals (first
    | exact pw_readReg _
    | exact pw_pure _
    | exact pw_of_g (@okW.ArmFull.Functions.EL2Enabled W sX _ _)
    | refine pw_bind ?_ fun _ => ?_
    | refine pw_ite _ ?_ ?_
    | (split <;> skip)))

/-- Satisfiability witness for `checkNV_val`'s premise. -/
theorem checkNV_val_sat : ((0 : Int) == 4) = false := by decide

end

end IsaWitness.Std.Cycle.Proof.SysGen
