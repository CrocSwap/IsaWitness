/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunMachineTop
public import IsaWitness.Arch.Interface.UserView

import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleFrameBase
public import IsaWitness.ModelIface.Step.Export.InterruptCfg
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3InterruptMain
public import IsaWitness.ModelIface.Arch.Export.S3InterruptRoute
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Step.Export.S3SyncEnd

/-! Project the parked user registers at the actual exception level. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.FaultProjection
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
set_option autoImplicit false

/-- Extended user state, including the four saved fields outside projRegs. -/
def SavedAt (s t : State) : Prop :=
  t.regs.PSTATE.EL ≠ 0#2 ∧ projRegs t = projRegs s ∧
  (spsrAt t.regs).extractLsb' 24 1 = s.regs.PSTATE.DIT ∧
  (spsrAt t.regs).extractLsb' 12 1 = s.regs.PSTATE.SSBS ∧
  (spsrAt t.regs).extractLsb' 10 2 = s.regs.PSTATE.BTYPE ∧
  (spsrAt t.regs).extractLsb' 20 1 = s.regs.PSTATE.IL

/-- `SavedAt`, except that the saved BTYPE may also be 0. An entry with any BTYPE
satisfies it: the model may clear the saved field for a data abort. -/
def SavedOrClear (s t : State) : Prop :=
  t.regs.PSTATE.EL ≠ 0#2 ∧ projRegs t = projRegs s ∧
  (spsrAt t.regs).extractLsb' 24 1 = s.regs.PSTATE.DIT ∧
  (spsrAt t.regs).extractLsb' 12 1 = s.regs.PSTATE.SSBS ∧
  ((spsrAt t.regs).extractLsb' 10 2 = s.regs.PSTATE.BTYPE ∨
    (spsrAt t.regs).extractLsb' 10 2 = 0#2) ∧
  (spsrAt t.regs).extractLsb' 20 1 = s.regs.PSTATE.IL

/-- `SaveProfile` without a condition on BTYPE. -/
structure SaveFeatures (s : State) : Prop where
  el : s.regs.PSTATE.EL = 0#2
  dit : featureAt s.regs .FEAT_DIT = true
  ssbs : featureAt s.regs .FEAT_SSBS = true
  bti : featureAt s.regs .FEAT_BTI = true

/-- These feature guards make the conditional SPSR equations usable.
A cleared BTYPE has the same value as the incoming zero. -/
structure SaveProfile (s : State) : Prop where
  el : s.regs.PSTATE.EL = 0#2
  dit : featureAt s.regs .FEAT_DIT = true
  ssbs : featureAt s.regs .FEAT_SSBS = true
  bti : featureAt s.regs .FEAT_BTI = true
  zero : s.regs.PSTATE.BTYPE = 0#2

theorem SaveProfile.features {s : State} (p : SaveProfile s) : SaveFeatures s :=
  ⟨p.el, p.dit, p.ssbs, p.bti⟩

/-- From BTYPE 0 both cases of the saved field are the exact one. -/
theorem SavedOrClear.exact {s t : State} (h : SavedOrClear s t)
    (zero : s.regs.PSTATE.BTYPE = 0#2) : SavedAt s t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.elim id (fun e => e.trans zero.symm), h.2.2.2.2.2⟩

theorem of_abort_orClear {s t : State} {c : Cfg} {acc : AccessDescriptor}
    {aligned : Bool} {va : BitVec 64} (p : SaveFeatures s)
    (h : AbortUserProjection s c acc aligned va t) : SavedOrClear s t := by
  obtain ⟨el, _, lvl, _, _, target, addr, flags, gp, sp, rw, ro, fc, fs, low, _⟩ := h
  have nonzero : t.regs.PSTATE.EL ≠ 0#2 := by
    rw [target]; rcases lvl with rfl | rfl <;> decide
  have pc : elrAt t.regs = s.regs._PC := by
    rcases lvl with rfl | rfl <;> simp [elrAt, target] <;> exact addr
  have saved : SavedUserSpsr s.regs (spsrAt t.regs) := by
    rcases lvl with rfl | rfl <;> simp [spsrAt, target] <;> exact flags
  obtain ⟨n,z,c,v,il,dit,ssbs,bt⟩ := saved
  refine ⟨nonzero, ?_, dit p.dit, ssbs p.ssbs, bt p.bti, il⟩
  simp [projRegs, p.el, nonzero, pc, sp, gp, fc, fs, rw, ro, n, z, c, v]
  exact funext low

theorem of_abort {s t : State} {c : Cfg} {acc : AccessDescriptor}
    {aligned : Bool} {va : BitVec 64} (p : SaveProfile s)
    (h : AbortUserProjection s c acc aligned va t) : SavedAt s t :=
  (of_abort_orClear p.features h).exact p.zero

open ArmFull.Functions IsaWitness.ModelIface IsaWitness.Std.Cycle
open IsaWitness.Release.Export.TwoRunMachineTop
open IsaWitness.Export.S3InterruptRoute
open IsaWitness.Cycle.Proof.User
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

private theorem taken_projection {s t : State} {req : InterruptReq}
    (p : SaveFeatures s) (ready : StepReady s) (config : CycleInterruptEntryConfig s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1)
    (irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    SavedOrClear s t ∧ (∀ va, cfgAt t va = cfgAt s va) ∧ t.mem = s.mem := by
  obtain ⟨entry, nmi, tme, ras⟩ := config
  have ed := Step.S3SyncEnd.Facts.edscrOk_of_off s ready.off
  have hcr := takePending_hcr_of_route s req ready.user ready.off entry nmi tme ed (.inl tge) taken
  obtain ⟨el, rec, kind, levels, target, receipt, below⟩ :=
    takePending_irq_of_route s req ready.user ready.off entry nmi tme ed (.inl tge) taken
  have low : t.regs.PSTATE.EL ≠ 3#2 := target ▸ below irq
  have outcome : InterruptOutcome .irq s t := by
    refine ⟨el, rec, _, _, levels, ?_, target, receipt, ?_⟩
    · rw [kind]; rfl
    · rw [kind]; intro bad; cases bad
  obtain ⟨u, dest, r, off, ctx, quiet, take, z, _⟩ :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3InterruptMain.takePending_cut ready.user ready.off entry nmi tme ras taken
  have vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 =
      (s.regs._Z[i]).extractLsb' 0 128 := by
    intro i
    have v := Arch.UserEntryVlow.Facts.low dest r _ off u ctx quiet _ t take i
    rwa [z] at v
  refine ⟨?_, Leak.AtEL.IrqCfg.cfgAt_of_interrupt outcome p.el ready.user.aarch64
    entry.2.2.2.2.1 host low hcr⟩
  obtain ⟨q,d,reads,pc,spsr,_⟩ := receipt
  have regs := projRegs_of_interrupt p.el ready.user.aarch64 outcome vec (by rw [target, pc])
  have nz : t.regs.PSTATE.EL ≠ 0#2 := by
    rw [target]; rcases levels with rfl | rfl | rfl <;> decide
  have eq : spsrAt t.regs = entrySpsr q rec d := by
    rcases levels with rfl | rfl | rfl <;> simp [spsrAt, target] <;> exact spsr
  have flags : SavedUserSpsr s.regs (spsrAt t.regs) := by
    rw [eq]
    exact savedUserSpsr_of_reads ready.user.aarch64 reads
  obtain ⟨_,_,_,_,il,dit,ssbs,bt⟩ := flags
  exact ⟨nz, regs, dit p.dit, ssbs p.ssbs, bt p.bti, il⟩

/-- In the host routing profile the poll either skips or raises a taken
IRQ. The latter is caught by topHandler without running the instruction. -/
theorem async_projection_orClear {s t : State}
    (p : SaveFeatures s) (ready : StepReady s) (config : CycleInterruptEntryConfig s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1)
    (irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1)
    (h : AsyncInterruptOutcome s t) :
    SavedOrClear s t ∧ (∀ va, cfgAt t va = cfgAt s va) ∧ t.mem = s.mem := by
  have poll := fun req => Arch.S3Interrupt.Facts.takePendingInterrupts_transported_arch
    s req ready.user ready.off config.1 config.2.1 config.2.2.1 config.2.2.2
    (Step.S3SyncEnd.Facts.edscrOk_of_off s ready.off)
  rcases h with ⟨req,u,draw,run⟩ | ⟨req,u,v,e,draw,run,done⟩
  · cases IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleFrameBase.cycleDraws_state draw
    rcases poll req with ⟨_,skip,_⟩ | ⟨_,_,_,_,hit,_⟩
    · rw [skip] at run; cases run
    · rw [hit] at run; cases run
  · cases IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleFrameBase.cycleDraws_state draw
    rcases poll req with ⟨_,skip,_⟩ | ⟨w,_,_,_,hit,_⟩
    · rw [skip] at run; cases run
    · rw [hit] at run
      cases run
      change EStateM.Result.ok () v = (EStateM.Result.ok () t : EStateM.Result (Sail.Error exception) State Unit) at done
      cases done
      exact taken_projection p ready config host tge irq hit

/-- `async_projection_orClear` from BTYPE 0. -/
theorem async_projection {s t : State}
    (p : SaveProfile s) (ready : StepReady s) (config : CycleInterruptEntryConfig s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1)
    (irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1)
    (h : AsyncInterruptOutcome s t) :
    SavedAt s t ∧ (∀ va, cfgAt t va = cfgAt s va) ∧ t.mem = s.mem :=
  (async_projection_orClear p.features ready config host tge irq h).imp_left (·.exact p.zero)

end IsaWitness.Release.Export.FaultProjection
end
