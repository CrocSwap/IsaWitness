/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdGate
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.SvebBtypeEnd
public import IsaWitness.Release.Export.Walk.CallFrames
import IsaWitness.Release.Export.MemReadCallOk
import IsaWitness.Release.Export.MemWriteCallOk
import IsaWitness.Release.Export.ProfileCallOk
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.Release.Export.SveV1Closed

/-! `Enabled` over one whole cycle. An instruction word that passes `checkControls` leaves the control registers that decide
whether vector instructions may run as they are, so the next instruction may use vectors too.
The premise about the first state is `S3Rebuild.Start` alone. A proof about a program knows more about its states; this fact
does not need more. -/
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs userPcall userPcall_at_exec userPcall_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.ExcCallOk (ExcCtx excCallOk_bti excCallOk_fp excCallOk_spAlign excCallOk_takeException excCtx_of)
open IsaWitness.Release.Export.GcsCallsPT (gcsPopPT_user gcsPushPT_user profilePT_user)
open IsaWitness.Release.Export.MemReadCallOk (memReadP_callOkUnder_userPcall memRead_callOkUnder_userPcall)
open IsaWitness.Release.Export.MemWriteCallOk (memWritePO_callOkUnder_userPcall memWriteP_callOkUnder_userPcall memWrite_callOkUnder_userPcall)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export IsaWitness.Release.Export.Walk
open CycleKeepsUser CycleKeepsUserOk CycleKeepsUserSplitPT CycleKeepsUserSplitPL
open S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUserSplitPLWitness
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory
open GcsCallsPT IsaWitness.Release.Export.ProfileCallOk MemReadCallOk IsaWitness.Release.Export.MemWriteCallOk ExcCallOk
open IsaWitness.Std.Mem.CallFootprintOk IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts

def protectedLocs := avoidLocs ++ controls

def checkControls (w : BitVec 32) : Bool :=
  writesOkL protectedLocs w &&
    ((candidates w).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls))

def KeepsControls (w : BitVec 32) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory protectedLocs w

private theorem memSafe : ∀ y ∈ memReadOkWrites15, ∀ l ∈ protectedLocs,
    y.overlaps l = false := by decide +kernel

private theorem profilerSafe : ∀ y ∈ profileWs, ∀ l ∈ protectedLocs,
    y.overlaps l = false := by decide +kernel

theorem keeps_of_check {w : BitVec 32} (h : checkControls w = true) : KeepsControls w := by
  simp only [checkControls, Bool.and_eq_true] at h
  obtain ⟨wr,calls⟩ := h
  refine formAvoidsOkPL_of_checkL wr ?_
  intro d hd k hk
  have hc := List.all_eq_true.mp calls d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  have allowed : k ∈ pathCalls := of_decide_eq_true (List.all_eq_true.mp hc k hk)
  have ctx : ∀ s, userPcall s → ExcCtx s :=
    fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  simp only [pathCalls, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_bti _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_spAlign _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_fp _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_takeException _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨_, .inr profilePT_user, profilerSafe⟩
  · exact ⟨[], .inr gcsPopPT_user, by simp⟩
  · exact ⟨[], .inr gcsPushPT_user, by simp⟩
  · exact ⟨_, .inr (memRead_callOkUnder_userPcall _), memSafe⟩
  · exact ⟨_, .inr (memReadP_callOkUnder_userPcall _), memSafe⟩
  · exact ⟨_, .inr (memWrite_callOkUnder_userPcall _), memSafe⟩
  · exact ⟨_, .inr (memWriteP_callOkUnder_userPcall _), memSafe⟩
  · exact ⟨_, .inr (memWritePO_callOkUnder_userPcall _), memSafe⟩

theorem nextControls {real : Type} [SailReal real] [SailReal.Laws real] {s t : State} {w : BitVec 32}
    (r : ∃ c acc f, S3Rebuild.Start real fullInventory s c acc w f) (hw : KeepsControls w) (cyc : UserCycle real fullInventory s t) :
    Agree controls s.regs t.regs := by
  obtain ⟨_,_,_,B⟩ := r
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    s3V2Facts_of_remaining fullInstance rfl
  refine agree_comp (agree_seeReset (by decide) s) ?_
  exact cycle_agree_splitPL (ls := controls) (als := protectedLocs)
    (by decide +kernel) (by decide +kernel) (fun _ h => List.mem_append_right _ h)
    (fun a b h => userPcall_det a b (agree_sub (fun _ h => List.mem_append_left _ h) h))
    IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS
    (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT)
    (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr B.H B.hK B.hP) B.hfetch hw cyc

theorem Enabled.next {real : Type} [SailReal real] [SailReal.Laws real] {s t : State} {w : BitVec 32}
    (h : Enabled s) (r : ∃ c acc f, S3Rebuild.Start real fullInventory s c acc w f) (hw : KeepsControls w)
    (cyc : UserCycle real fullInventory s t) : Enabled t :=
  h.transport (nextControls r hw cyc)

end IsaWitness.Std.Simd
end
