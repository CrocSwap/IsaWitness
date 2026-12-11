/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWriteTagWrapper
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWriteTagPrefix
public import IsaWitness.Chip.GB10.MsrWriteWrapperPhase
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip.GB10.MsrKnownKeyLiveness
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Arch.SysTableRows
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem systemContext (s : State) (ctx : Active s) (dbg : DebugResourcesWellFormed s.regs) :
    SysEl0Ctx s.regs := by
  have user := ((cycleExecReady_iff s).1 ctx.phase).1.user
  refine ⟨user.el0, user.aarch64, featureAt_of_commonFeature (matchesChip_of_full ctx.hardware) gb10_no_rme,
    user.pmuCounters, dbg, ?_⟩
  intro target ec u same level supported
  have atU := ctx.same same
  have entry := ((cycleExecReady_iff u).1 atU.phase).1.user
  have kinds : (ec = 0 ∨ ec = 7 ∨ ec = 24) ∨ ec = 25 ∨ ec = 29 := by
    rcases supported with h | h | h | h | h <;> simp [h]
  obtain ⟨t, got, done⟩ := gb10_msrSystemTrap_ready target ec u atU.phase atU.encoding atU.hardware level
    (fun _ => (el2Enabled_at_user u entry).trans atU.enabled) kinds
  rw [got]
  exact Or.inr rfl

private def TagState (s : State) : Prop := Active s ∧ DebugResourcesWellFormed s.regs

private theorem tagInputs (rt : BitVec 5) : MsrWriteTags.Inputs rt TagState := by
  intro s live
  obtain ⟨ctx, dbg⟩ := live
  have user := ((cycleExecReady_iff _).1 ctx.phase).1.user
  refine ⟨systemContext s ctx dbg, user.noAArch32Above, user.aa64el0, ?_, ?_, ?_⟩
  · intro u eq
    exact ⟨ctx.same eq, eq.symm ▸ dbg⟩
  · have clock : Keeps (writeReg Register.__clock_divider 63 : SailM PUnit) := by msr_concrete_write
    exact ⟨clock s ctx, dbg⟩
  · intro v
    let u : State := {s with regs := Forms.AddSubShift.writeX64 rt v s.regs}
    have ran : X_set rt.toNat 64 v s = .ok () u := SysTable.xSetSpec rt v s
    have gp := Known.ArmFull.Functions.X_set rt.toNat 64 v s ctx
    rw [ran] at gp
    refine ⟨u, ran, gp, ?_⟩
    dsimp only [u]
    unfold Forms.AddSubShift.writeX64
    split <;> exact dbg


end IsaWitness.Chip.GB10.MsrPhase

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false

private theorem executePhase (x : Msr.Fields) (s : State) (ctx : Active s) :
    CycleOutcomeReady CycleExecReady CycleEpilogueReady (Msr.execute x s) := by
  have kept : Keeps (Msr.execute x) := sysRegWrite_phase _ _ _ _ _ x.rt
  have h := kept s ctx
  cases hr : Msr.execute x s with
  | ok v t =>
    rw [hr] at h
    exact (show Active t from h).phase
  | error err t =>
    rw [hr] at h
    cases err <;> simp only [CycleOutcomeReady] at h ⊢
    all_goals first | exact h.phase | (split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> first | exact h | exact h.phase)

end IsaWitness.Chip.GB10.MsrPhase
namespace IsaWitness.Chip.GB10
open MsrPhase

/-- Full selected-decoder outcome for MSR (register) on the release VHE state, for arbitrary selectors and Rt. -/
theorem gb10_msrRegister_outcome {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (ready : UserReady Msr.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Msr.encode x)) s := by
  apply gb10_msr_decoderOutcome_of_execute x s ready phase latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have phase' : CycleExecReady after := cycleExecReady_see s Msr.form.seeIndex phase
  have before := Active.of_vhe phase latch shape
  have afterLatch : ThisInstrA64 after.regs := thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  have ctx : Active after := ⟨phase', afterLatch, before.hardware, before.enabled, before.tidcp⟩
  have dbg : DebugResourcesWellFormed after.regs := ready.census.debugResources
  have user := ((cycleExecReady_iff after).1 phase').1.user
  have tags := MsrWriteTags.msr_execute_tags x after TagState (tagInputs x.rt) ⟨ctx, dbg⟩ user
  exact ⟨tags.1, tags.2, executePhase x after ctx⟩

end IsaWitness.Chip.GB10
end
