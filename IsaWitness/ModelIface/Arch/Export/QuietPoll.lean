/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt

/-!
# Quiet interrupt poll (D2b)

`TakePendingInterrupts` decides from the state, not from the cycle's request (whose six take flags
`cycleDraws` forces true). From an EL0 AArch64 user state it returns `false` without effect when no
interrupt is pending there: no physical GIC interrupt pending (`__GIC_Pending = none`; the model's
physical FIQ and SError lines are constant `false`), and no virtual interrupt routed to EL0's
regime (`HCR_EL2.TGE = 1`, or `AMO = IMO = FMO = 0`). This holds for every request.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
include hMF hPR
set_option linter.unusedSectionVars false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

namespace IsaWitness.ModelIface.Arch.Export.QuietPoll

/-- No interrupt is pending at `r`: no physical GIC interrupt, and no virtual interrupt for
EL0's regime (`TGE = 1`, or none of `AMO`/`IMO`/`FMO` routes one). -/
def QuietPend (r : Regs) : Prop :=
  Register.__GIC_Pending.get r = none ∧
    (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) = 1#1 ∨
      (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get r) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get r) = 0#1))

private def ZeroOn (P : IsaWitness.Std.State → Prop) (m : SailM (Bool × Bool × Bool)) : Prop :=
  ∀ st v fin, P st → m st = .ok v fin → v = (false, false, false)

private theorem zeroOn_bind_keep {α : Type} {P : IsaWitness.Std.State → Prop} (m : SailM α)
    (k : α → SailM (Bool × Bool × Bool)) (hm : ∀ st v fin, P st → m st = .ok v fin → P fin)
    (hk : ∀ a, ZeroOn P (k a)) : ZeroOn P (m >>= k) := by
  intro st v fin hp h
  cases e : m st with
  | ok a mid =>
    simp only [bind, EStateM.bind, e] at h
    exact hk a mid v fin (hm st a mid hp e) h
  | error _ _ => simp only [bind, EStateM.bind, e] at h; cases h

private theorem zeroOn_bind_val {α : Type} {P : IsaWitness.Std.State → Prop} (m : SailM α)
    (k : α → SailM (Bool × Bool × Bool)) (a0 : α)
    (hm : ∀ st v fin, P st → m st = .ok v fin → v = a0)
    (hk : ZeroOn (fun _ => True) (k a0)) : ZeroOn P (m >>= k) := by
  intro st v fin hp h
  cases e : m st with
  | ok a mid =>
    simp only [bind, EStateM.bind, e] at h
    rw [hm st a mid hp e] at h
    exact hk mid v fin trivial h
  | error _ _ => simp only [bind, EStateM.bind, e] at h; cases h

private theorem zeroOn_bind_any {α : Type} (m : SailM α) (k : α → SailM (Bool × Bool × Bool))
    (hk : ∀ a, ZeroOn (fun _ => True) (k a)) : ZeroOn (fun _ => True) (m >>= k) :=
  zeroOn_bind_keep m k (fun _ _ _ _ _ => trivial) hk

private theorem zeroOn_pure {P : IsaWitness.Std.State → Prop} (v : Bool × Bool × Bool)
    (h : v = (false, false, false)) : ZeroOn P (pure v) := by
  intro st out fin _ hr
  change EStateM.Result.ok v st = .ok out fin at hr
  cases hr
  exact h

private theorem physBits (m : BitVec 3) :
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (((0#1 +++ 0#1) +++ 0#1) &&& ~~~m) 2]) ==
        1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (((0#1 +++ 0#1) +++ 0#1) &&& ~~~m) 1]) ==
        1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (((0#1 +++ 0#1) +++ 0#1) &&& ~~~m) 0]) ==
        1#1) = (false, false, false) := by
  revert m
  decide +kernel

/-- With no GIC interrupt pending, the physical survey reports no SError and no IRQ (FIQ is
constant `false`). -/
theorem physical_quiet (mask : BitVec 3) (st : IsaWitness.Std.State) (v : Bool × Bool × Bool)
    (fin : IsaWitness.Std.State) (hg : Register.__GIC_Pending.get st.regs = none)
    (h : AArch64_PendingUnmaskedPhysicalInterrupts mask st = .ok v fin) :
    v = (false, false, false) := by
  have z : ZeroOn (fun t => Register.__GIC_Pending.get t.regs = none)
      (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
    unfold AArch64_PendingUnmaskedPhysicalInterrupts
    repeat (refine zeroOn_bind_keep _ _ (fun st v fin hp h => by
      obtain ⟨_, t', run, hr, -⟩ := draw_keeps _ st
      rw [run] at h; cases h; rw [hr]; exact hp) fun _ => ?_)
    refine zeroOn_bind_val _ _ (false, false) (fun st v fin hp h => ?_) ?_
    · simp only [IRQPending, __GIC_InterruptPending, bind, EStateM.bind, readReg] at h
      have r : (PreSail.readReg Register.__GIC_Pending : SailM (Option InterruptID)) st =
          .ok (Register.__GIC_Pending.get st.regs) st := rfl
      rw [r, hp] at h
      cases h
      rfl
    · dsimp only [FIQPending, IsPhysicalSErrorPending]
      repeat (first
        | refine zeroOn_bind_any _ _ fun _ => ?_
        | split
        | (dsimp only; done))
      exact zeroOn_pure _ (physBits _)
  exact z st v fin hg h

private theorem virtBits (vse vi vf amo imo fmo : BitVec 1) (m : BitVec 3)
    (h : amo = 0#1 ∧ imo = 0#1 ∧ fmo = 0#1) :
    let bits := ((vse +++ (vi +++ vf)) &&& (amo +++ (imo +++ fmo))) &&& ~~~m
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 2]) == 1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 1]) == 1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 0]) == 1#1) = (false, false, false) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  revert vse vi vf m
  decide +kernel

private theorem zeros3 (m : BitVec 3) :
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 2]) == 1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 1]) == 1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 0]) == 1#1) =
      (false, false, false) := by
  revert m
  decide +kernel

/-- With no virtual interrupt routed to EL0's regime, the virtual survey reports none. -/
theorem virtual_quiet (s : IsaWitness.Std.State) (mask : BitVec 3)
    (el0 : s.regs.PSTATE.EL = EL0) (noNmi : featureAt s.regs .FEAT_NMI = false)
    (hq : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1 ∨
      (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1)) :
    ∃ t, AArch64_PendingUnmaskedVirtualInterrupts mask s = .ok (false, false, false) t ∧
      Same s t := by
  obtain ⟨_, wa, first, ar, am, aTags, ae⟩ := keeps_occ_draw 2868
    (fun l => (undefined_bitvector_at l 1 : SailM (BitVec 1))) (fun _ t => ⟨_, rfl⟩) s
  obtain ⟨_, wb, second, br, bm, bt, be⟩ := keeps_occ_draw 2869
    (fun l => (undefined_bitvector_at l 3 : SailM (BitVec 3))) (fun _ t => ⟨_, rfl⟩) wa
  simp only [bind, EStateM.bind] at first second
  have frame : Same s wb := ⟨br.trans ar, bm.trans am, bt.trans aTags, be.trans ae⟩
  let u := (el2Enabled wb).2
  have pre : EL2Enabled () wb = .ok (el2Enabled wb).1 u := el2Enabled_run wb
  have ur : u.regs = s.regs := (el2Enabled_regs wb).trans frame.1
  have proofFrame := IsaWitness.Std.Translate.Proof.el2Enabled_frame wb
  have same : Same s u :=
    ⟨ur, proofFrame.2.1.trans frame.2.1, proofFrame.2.2.2.2.2.2.trans frame.2.2.1,
      proofFrame.2.2.1.trans frame.2.2.2⟩
  have rwP : readReg Register.PSTATE wb = .ok s.regs.PSTATE wb := by rw [← frame.1] <;> rfl
  have rwH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by
    rw [← ur] <;> rfl
  have query : HaveFeatNMI () u = .ok false u := by
    unfold HaveFeatNMI
    exact (show featureAt u.regs .FEAT_NMI = false by rwa [ur]) ▸
      isFeatureImplemented_query .FEAT_NMI u
  refine ⟨u, ?_, same⟩
  cases w : (el2Enabled wb).1
  · simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
      rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply]
    exact congrArg (fun v => EStateM.Result.ok v u) (zeros3 mask)
  · by_cases tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1
    · have hr : _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
          _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
          _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1 := by
        rcases hq with h1 | h
        · rw [tge] at h1; exact absurd h1 (by decide)
        · exact h
      simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
        rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply,
        rwH, tge, query]
      exact congrArg (fun v => EStateM.Result.ok v u)
        (virtBits _ _ _ _ _ _ mask hr)
    · have off := beq_eq_false_iff_ne.mpr tge
      simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
        rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply,
        rwH, off]
      exact congrArg (fun v => EStateM.Result.ok v u) (zeros3 mask)

private theorem leadFrom_bindGuard {α β : Type} {s0 t : IsaWitness.Std.State} {m : SailM α}
    {k : α → SailM β} {P : SailM β → Prop} {G : α → Prop}
    (hm : Same s0 t → ∃ v, Keeps m t v ∧ G v)
    (hk : ∀ v t', G v → LeadFrom s0 (k v) t' P) : LeadFrom s0 (m >>= k) t P := by
  intro e
  obtain ⟨v, ⟨u, hr, a, b, c, d⟩, guard⟩ := hm e
  obtain ⟨Y, endState, supported, frame, result⟩ :=
    hk v u guard ⟨a.trans e.1, b.trans e.2.1, c.trans e.2.2.1, d.trans e.2.2.2⟩
  exact ⟨Y, endState, supported, frame, by simpa only [bind, EStateM.bind, hr] using result⟩

/-- **D2b.** From an EL0 AArch64 user state with no interrupt pending (`QuietPend`), the
pending-interrupt check returns `false` for every request, keeping registers, memory, tags and
events. -/
theorem takePending_quiet (s : IsaWitness.Std.State) (req : InterruptReq)
    (user : Debug.UserCtx s) (noNmi : featureAt s.regs .FEAT_NMI = false)
    (hq : QuietPend s.regs) :
    ∃ t, TakePendingInterrupts req s = .ok false t ∧ Same s t := by
  have a64 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false := by
    intro t same
    have query := usingAArch32_false t (same.1 ▸ user.aarch64)
      (by rw [same.1, user.aa64el0]; rfl)
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have virtual : ∀ t mask, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask)
      t v ∧ v = (false, false, false) := by
    intro t mask same
    obtain ⟨u, run, fr⟩ := virtual_quiet t mask (same.1 ▸ user.el0) (same.1 ▸ noNmi)
      (by rw [same.1]; exact hq.2)
    exact ⟨_, ⟨u, run, fr.1, fr.2.1, fr.2.2.1, fr.2.2.2⟩, rfl⟩
  have physical : ∀ t mask, Same s t → ∃ v,
      Keeps (AArch64_PendingUnmaskedPhysicalInterrupts mask) t v ∧ v = (false, false, false) := by
    intro t mask same
    obtain ⟨v, kept⟩ := IntHookEl0.keeps_of_rframe
      (IntHookEl0.pendPhys_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
    have ⟨out, result, _⟩ := kept
    exact ⟨v, kept, physical_quiet mask t v out (by rw [same.1]; exact hq.1) result⟩
  suffices H : LeadFrom s (TakePendingInterrupts req) s (fun Y => Y = pure false) by
    obtain ⟨Y, t, hY, same, hrun⟩ := H ⟨rfl, rfl, rfl, rfl⟩
    subst hY
    exact ⟨t, hrun, same⟩
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => a64 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => virtual _ _ e) fun v _ hv => ?_
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => physical _ _ e) fun p _ hp => ?_
  subst hv hp
  simp only [ite_self, Bool.or_false, Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
  exact leadFrom_refl rfl

end IsaWitness.ModelIface.Arch.Export.QuietPoll
