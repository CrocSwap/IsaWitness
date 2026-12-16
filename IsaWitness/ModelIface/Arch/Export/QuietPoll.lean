/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt

/-!
# Quiet interrupt poll (D2b)

A pending-interrupt check whose request clears all six take flags returns `false` without effect
from an EL0 AArch64 user state: every pending flag is masked by its take flag before any entry.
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

/-- **D2b.** With all six take flags clear, `TakePendingInterrupts` returns `false` from an EL0
AArch64 user state, at a state with the same registers, memory, tags and events. -/
theorem takePending_quiet (s : IsaWitness.Std.State) (req : InterruptReq)
    (user : Debug.UserCtx s)
    (hSE : req.take_SE = false) (hvSE : req.take_vSE = false)
    (hIrq : req.take_IRQ = false) (hvIrq : req.take_vIRQ = false)
    (hFiq : req.take_FIQ = false) (hvFiq : req.take_vFIQ = false) :
    ∃ t, TakePendingInterrupts req s = .ok false t ∧ Same s t := by
  have a64 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false := by
    intro t same
    have query := usingAArch32_false t (same.1 ▸ user.aarch64)
      (by rw [same.1, user.aa64el0]; rfl)
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have virtual : ∀ t mask, Same s t →
      ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t v := fun t mask same =>
    IntHookEl0.keeps_of_rframe
      (IntHookEl0.pendVirt_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
  have physical : ∀ t mask, Same s t →
      ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts mask) t v := fun t mask same =>
    IntHookEl0.keeps_of_rframe
      (IntHookEl0.pendPhys_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
  suffices H : LeadFrom s (TakePendingInterrupts req) s (fun Y => Y = pure false) by
    obtain ⟨Y, t, hY, same, hrun⟩ := H ⟨rfl, rfl, rfl, rfl⟩
    subst hY
    exact ⟨t, hrun, same⟩
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => a64 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bind (fun e => virtual _ _ e) fun _ _ => ?_
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bind (fun e => physical _ _ e) fun _ _ => ?_
  simp only [hSE, hvSE, hIrq, hFiq, hvIrq, hvFiq, Bool.not_false, ite_true,
    Bool.or_false, Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
  exact leadFrom_refl rfl

end IsaWitness.ModelIface.Arch.Export.QuietPoll
