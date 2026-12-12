/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcScopeIntro
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
import IsaWitness.Std.Cycle.Proof.DcVa.DcNew
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Kit.Memory.Internal.MpamEL0
import all IsaWitness.Std.Model.Regime

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.Mem
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false
 
private theorem tmeOff {r : Regs} (h : UserView.CycleSynchronousEntryConfig r) :
    featureAt r .FEAT_TME = false := h.2.1

/-- Constructor provenance only fixes the registers. Its choice state and
memory need not be those of the caller. -/
public theorem dcZero_scope {W : Footprint} {sX u : State}
    (hC : GapCtx W sX) (hu : ExecInvW W sX u) (va : BitVec 64)
    (acc : AccessDescriptor) (hd : DcZeroDesc u.regs acc) :
    ∃ c, DcScope u va acc c ∧ acc.acctype = .AccessType_DCZero := by
  obtain ⟨s, t, hr, he⟩ := hd
  have hStep := hu.1.1.1.1
  have hNS := hu.1.1.1.2
  have hSec : security0 u.regs = .SS_NonSecure := by
    unfold security0
    simp only [hNS.1, hNS.2.1, hNS.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have h0 : s.regs.PSTATE.EL = EL0 := hr.symm ▸ hStep.user.el0
  have h32 : noAArch32Above s.regs := hr.symm ▸ hStep.user.noAArch32Above
  have hv : SecurityEncodingValid s.regs := hr.symm ▸ hStep.user.securityEncoding
  have h64 : featureAt s.regs .FEAT_AA64EL0 = true := hr.symm ▸ hStep.user.aa64el0
  have hn : s.regs.PSTATE.nRW = 0#1 := hr.symm ▸ hStep.user.aarch64
  have hnew := dcNew_run s .AccessType_DCZero (mpamGPR0 s.regs) (mpamGPR0Sites s.regs) h0 h32 hv
    (fun q hq => genMpamCurDCZero_run s.regs q hq h0 h32 h64 hv hn)
  let z := skipState (mpamGPR0Sites s.regs) (skipState (security0Sites s.regs) (bumpState 769 s))
  have hz : z.regs = u.regs := by simp only [z, skipState_regs, bump_regs, hr]
  have ht : featureAt u.regs .FEAT_TME = false := tmeOff hu.1.1.2.1.1
  have hT : HaveTME () z = .ok false z := by rw [HaveTME, feature_run, hz, ht]
  unfold CreateAccDescDCZero at he
  rw [bind_okS hnew] at he
  simp only [bind, EStateM.bind, show HaveTME () (skipState (mpamGPR0Sites s.regs) (skipState (security0Sites s.regs) (bumpState 769 s))) = .ok false z from hT, Bool.false_eq_true, ↓reduceIte, pure,
    EStateM.pure] at he
  injection he with eq _
  have hsec : security0 s.regs = .SS_NonSecure := by rw [hr, hSec]
  obtain ⟨c, hc⟩ := dcScope_of_fields hC hu va acc (by rw [← eq]; exact h0)
    (by rw [← eq]; exact hsec) (by rw [← eq]; exact ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩)
    (by rw [← eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact ⟨c, hc, by rw [← eq]⟩

end IsaWitness.Std.Cycle.Proof.DcVa
