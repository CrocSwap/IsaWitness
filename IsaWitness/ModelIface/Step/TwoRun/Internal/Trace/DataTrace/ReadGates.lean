/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedQuantities

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

variable {W : Footprint} {sX : State}
theorem order_gate (s : State) (_inv : ExecInvW W sX s) :
    Runs (do pure ((← HaveLRCPC3Ext ()) && false)) s (fun b t => b = false ∧ Frame s t) := by
  refine Runs.bind ⟨_, _, feature_run .FEAT_LRCPC3 s, ?_⟩
  exact Runs.pure ⟨Bool.and_false _, Frame.refl _⟩

theorem order_pair_gate (pair : Bool) (s : State) (_inv : ExecInvW W sX s) :
    Runs (do pure ((← (do pure ((← HaveLRCPC3Ext ()) && pair))) && false)) s
      (fun b t => b = false ∧ Frame s t) := by
  refine Runs.bind (Runs.bind ⟨_, _, feature_run .FEAT_LRCPC3 s, ?_⟩)
  refine Runs.pure (Runs.pure ?_)
  exact ⟨Bool.and_false _, Frame.refl _⟩

theorem quantity_gate (va : BitVec 64) (n : Nat) (width : SizeOK n)
    (s : State) (_inv : ExecInvW W sX s) :
    Runs (do if (← HaveLSE2Ext ()) then AllInAlignedQuantity va n 16 else pure false) s
      (fun b t => (b = true → inQuantity16 va n) ∧ Frame s t) := by
  refine Runs.bind ⟨_, _, feature_run .FEAT_LSE2 s, ?_⟩
  cases featureAt s.regs .FEAT_LSE2
  · exact Runs.pure ⟨by simp, .refl _⟩
  · simp only [↓reduceIte, AllInAlignedQuantity]
    have h : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    refine Runs.bind (Runs.assert h (Runs.pure ?_))
    exact ⟨fun hq => hq, Frame.refl _⟩

theorem devpage_frame : FrameOk (ConstrainUnpredictable .Unpredictable_DEVPAGE2) := by
  intro t
  obtain ⟨_, h⟩ := devpage2_run t
  exact ⟨_, _, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end IsaWitness.Std.Leak.TypedMem
