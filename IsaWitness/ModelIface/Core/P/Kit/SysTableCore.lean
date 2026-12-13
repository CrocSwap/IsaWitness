/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.SysTableCore.Defs
import IsaWitness.ModelIface.Core.P.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.P.Kit.SysTable

@[expose] public section

/-! Shared source-wrapper equations for the keyed EL0 system-register table. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem enterLift {α β : Type} (x : SailM α) (k : α → SailME β β) :
    SailME.run ((liftM x : SailME β α) >>= k) = (x >>= fun v => SailME.run (k v)) := by
  funext s
  cases hx : x s <;>
    simp only [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, Bind.bind, EStateM.bind,
      ExceptT.run, ExceptT.mk, ExceptT.bindCont, Functor.map, EStateM.map, hx]

theorem runLift {α : Type} (m : SailM α) :
    SailME.run (liftM m : SailME α α) = m := by
  funext s
  cases h : m s <;>
    simp [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
      ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
      Bind.bind, EStateM.bind, pure, EStateM.pure, h]

theorem liftInt (n : Nat) :
    (do undefined_int_at (← occLabel n) () : SailME Unit Int) =
      liftM (do undefined_int_at (← occLabel n) () : SailM Int) := rfl

theorem liftBits (n : Nat) :
    (do undefined_bitvector_at (← occLabel n) 64 : SailME Unit (BitVec 64)) =
      liftM (do undefined_bitvector_at (← occLabel n) 64 : SailM (BitVec 64)) := rfl

theorem liftBool (n : Nat) :
    (do undefined_bool_at (← occLabel n) () : SailME Unit Bool) =
      liftM (do undefined_bool_at (← occLabel n) () : SailM Bool) := rfl

/-- MRS consumes its two initial oracle sites before dispatching to the row handler. -/
theorem rawRead_run (t : BitVec 5) (body : BitVec 2 → SailM Unit) (tail : SailME Unit Unit) (s :
    State) :
    rawRead t body tail s =
      (body s.regs.PSTATE.EL >>= fun _ => SailME.run tail) (skipState [2895, 2896] s) := by
  simp only [rawRead, liftInt, enterLift, runLift]
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply,
    occLabel_run, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
        EStateM.get,
    pure, EStateM.pure, Regs.x_read64_total_spec _ _ t.isLt, skipState, List.foldl]
  rfl

theorem exceptPureBind {α β ε : Type} (a : α) (k : α → SailME ε β) :
    ExceptT.bind (ExceptT.pure a) k = k a := pure_bind a k

/-- MSR consumes its oracle sites, including the actual PMU query prefix, before dispatching. -/
theorem rawWrite_run (t : BitVec 5) (body : BitVec 2 → SailM Unit) (s : State)
    (sites : List Nat) (mask : BitVec 64)
    (hmask : PMUCounterMask () (bumpState 2897 s) = .ok mask (skipState sites (bumpState 2897 s))) :
    rawWrite t body s = body s.regs.PSTATE.EL (skipState ([2897] ++ sites ++ [2898, 2899]) s) := by
  simp only [rawWrite, liftInt, liftBits, liftBool, enterLift]
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, occLabel_run, PreSail.undefined_int_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
    Regs.x_read64_total_spec _ _ t.isLt]
  rw [hmask]
  dsimp only
  let u := skipState sites (bumpState 2897 s)
  obtain ⟨v, hv⟩ := undef_pure (.bits 64) trivial (nextLabel 2898 u) (bumpState 2898 u)
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2899 (bumpState 2898 u)) (bumpState 2899
      (bumpState 2898 u))
  simp only [Undef.run, u] at hv hb
  rw [hv]
  dsimp only
  rw [hb]
  dsimp only
  have hu : (bumpState 2899 (bumpState 2898 u)).regs = s.regs := skipState_regs sites _
  dsimp only [u] at hu
  simp only [hu, show (bumpState 2897 s).regs = s.regs from rfl, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  simp only [exceptPureBind]
  simp only [Prod.fst, Bool.false_eq_true, ↓reduceIte]
  change SailME.run ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= fun pst =>
    (liftM (body pst.EL) : SailME Unit Unit) >>= fun _ => pure ()) _ = _
  rw [enterLift]
  simp only [enterLift]
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, hu, pstate_get]
  have hs : skipState ([2897] ++ sites ++ [2898, 2899]) s = bumpState 2899 (bumpState 2898 u) := by
    simp only [skipState, u, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_append,
        List.foldl_nil]
  rw [hs]
  cases h : body s.regs.PSTATE.EL (bumpState 2899 (bumpState 2898 u)) <;>
    simp only [u] at h <;> simp only [u, h] <;> rfl

theorem currentELCheck_el0 (op0 op1 n m op2 : Int) (s : State) (h : s.regs.PSTATE.EL = EL0) :
    AArch64_CheckNVCondsIfCurrentEL op0 op1 n m op2 s = .ok false s := by
  have hn : s.regs.PSTATE.EL ≠ EL1 := by rw [h]; decide
  cases hv : s.regs.FeatureImpl[Int.toNatChecked (num_of_Feature .FEAT_NV)]! <;>
    simp only [AArch64_CheckNVCondsIfCurrentEL, HaveNVExt, IsFeatureImplemented,
        PreSail.readReg_apply,
      Bind.bind, EStateM.bind, pure, EStateM.pure] <;>
    rw [show (Register.FeatureImpl.get s.regs)[Int.toNatChecked (num_of_Feature .FEAT_NV)]! = _ from
        hv] <;>
    simp [EStateM.bind, PreSail.readReg_apply, hn, EStateM.pure]

theorem currentELTail_el0 (op0 op1 n m op2 : Int) (t : BitVec 5) (s : State) (h : s.regs.PSTATE.EL =
    EL0) :
    SailME.run (currentELTail op0 op1 n m op2 t) s = .ok () s := by
  rw [currentELTail, enterLift]
  simp only [Bind.bind, EStateM.bind, currentELCheck_el0 op0 op1 n m op2 s h,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- With FEAT_TME absent, the instruction decoder's system-access check returns on the original
  state. -/
theorem checkSystemAccess_off (op0 : BitVec 2) (op1 : BitVec 3) (n m : BitVec 4) (op2 : BitVec 3)
    (t : BitVec 5) (l : BitVec 1) (s : State) (off : featureAt s.regs .FEAT_TME = false) :
    AArch64_CheckSystemAccess op0 op1 n m op2 t l s = .ok () s := by
  simp [AArch64_CheckSystemAccess, HaveTME, IsFeatureImplemented, PreSail.readReg_apply,
    bind, EStateM.bind, pure, EStateM.pure, featureAt] at off ⊢
  rw [off]
  rfl


end
end IsaWitness.Std.SysTable
