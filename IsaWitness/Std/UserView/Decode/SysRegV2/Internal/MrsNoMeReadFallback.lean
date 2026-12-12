/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMELeaves
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private theorem kr_haveIDSExt : KeepsEl0Read (HaveIDSExt ()) := by
  unfold HaveIDSExt
  exact kr_isFeatureImplemented _

private theorem mrsIdsEC (ids : Bool) :
    let ec : Int := if ids then 24 else 0
    ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by
  cases ids <;> decide

private theorem ksme_bind_known {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (a : α) (runs : ∀ s, SysEl0Ctx s → m s = .ok (.ok a) s)
    (body : KeepsSysEl0ME (k a)) : KeepsSysEl0ME (m >>= k) := by
  intro s ctx
  simpa only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, runs s ctx] using body s ctx

macro "mrs_el0_run_v2" : tactic => `(tactic| (
  intro s ctx
  have el : s.regs.PSTATE.EL = 0#2 := ctx.el0
  iterate 8 (all_goals (
    try simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      EStateM.map, pure, ExceptT.pure, EStateM.pure, PreSail.readReg_apply,
      Std.pstate_get, el, EL0, EL1, EL2, EL3, BitVec.reduceBEq,
      Bool.and_true, Bool.false_eq_true, ite_false, ↓reduceIte, ↓reduceDIte]
    try rw [el]
    try (split <;> try contradiction)))
  all_goals rfl))

/-- In the EL0 context the elevated-read queries return false. The masked
dispatcher entry handles the reserved selector space before this fallback. -/
theorem kse_unallocatedSysRegAccess_read (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hnot_rcs : ¬ ((op0 = 1#2 ∨ op0 = 3#2) ∧ (CRn = 11#4 ∨ CRn = 15#4))) :
    KeepsSysEl0 (AArch64_UnallocatedSysRegAccess op0 op1 CRn op2 CRm true t) := by
  have hrcs_false : (((((Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2)) == 0b01#2) ||
      ((Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2)) == 0b11#2)) &&
      (((Sail.BitVec.castWidth (m := 4) (BitVec.slice CRn 0 4)) == 0b1011#4) ||
      ((Sail.BitVec.castWidth (m := 4) (BitVec.slice CRn 0 4)) == 0b1111#4))) : Bool) = false := by
    have slice2 : ∀ x : BitVec 2, Sail.BitVec.castWidth (m := 2) (BitVec.slice x 0 2) = x := by decide
    have slice4 : ∀ x : BitVec 4, Sail.BitVec.castWidth (m := 4) (BitVec.slice x 0 4) = x := by decide
    rw [slice2 op0, slice4 CRn]
    simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hnot_rcs
  unfold AArch64_UnallocatedSysRegAccess
  refine kse_sailME_run ?_
  simp only [hrcs_false, Bool.false_eq_true, ite_false, pure_bind, Bool.and_true]
  refine ksme_bind_read (ksmer_bind (ksmer_of_ksr (ksr_of_kr (kr_occLabel _)))
    (fun _ => ksmer_of_ksr (ksr_of_kr (kr_undef_bool _)))) fun _ => ?_
  refine ksme_bind_known false (by mrs_el0_run_v2) ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine ksme_bind_known false (by mrs_el0_run_v2) ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (refine ksme_bind_read ?_ (fun _ => ?_); focus ((repeat' (first
            | ksmer_step_no_unfold_v2
            | exact ksmer_of_ksr (ksr_of_kr kr_haveIDSExt)
            | (apply ksmer_of_ksr; ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
                exact ksr_trap _ _ (by decide) (by first | decide | exact mrsIdsEC _)))); done))
        | (refine ksme_bind_ite (fun _ => ?_) (fun _ => ?_))
        | (refine ksme_bind_throwUndef ?_; focus ((repeat' ksmer_step_no_unfold_v2); done))
        | (refine ksme_bind_assoc ?_))
    | (ev_head ite; refine ksme_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact ksme_pure _)
    | (ev_head ArmFull.SailME.throw; exact ksme_throw)
    | (ev_head ArmFull.sailThrow; exact ksme_throwUndef)
    | (apply ksme_of_kse; ev_head ArmFull.sailThrow; exact kse_throwUndef)
    | (apply ksme_of_kse; ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
        exact kse_trap _ _ (by decide) (by first | decide | exact mrsIdsEC _)))

end IsaWitness.Std.UserView.Decode.V2
end
