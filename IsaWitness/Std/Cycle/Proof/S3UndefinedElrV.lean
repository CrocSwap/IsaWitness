/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryVlow
public import IsaWitness.Std.Cycle.Proof.S3FetchExcElrV
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.Cycle.Proof.S3Undefined

public import IsaWitness.Std.Cycle.Proof.S3UndefinedV2
import all IsaWitness.Std.Cycle.Proof.S3UndefinedV2

/-!
# UNDEFINED entry with ELR and low Z lanes (pipeline A40, modsys)

`undefined_entryV2ElrV`: `undefined_entryV2Elr` plus the low 128 bits of every Z register kept, from
`takeException_vlow_iesb` at the same actual call. New file; the original is unchanged.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

theorem undefined_entryV2ElrV (s : State) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs) (kernel : KernelMaintainedCfg s.regs)
    (enc : __InstrEnc) (w : BitVec 32) (ex : exception)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    ∃ t, execHandler enc w ex s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .undefined s t ∧ EdscrOk t ∧ CycleEpilogueReady t ∧
      t.regs.bank_BitVec_64 (Exception.elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
      ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have rEl0 : s.regs.PSTATE.EL = 0#2 := step.user.el0
  have rA64 : s.regs.PSTATE.nRW = 0#1 := step.user.aarch64
  have rAa64 : featureAt s.regs .FEAT_AA64EL0 = true := step.user.aa64el0
  have a64 : UsingAArch32 () s = .ok false s := usingAArch32_false s rA64 (by simp [rAa64])
  obtain ⟨entry, rec, same, routed, hty⟩ := undefinedCutTy s rEl0
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have noTme : featureAt s.regs .FEAT_TME = false := controls.2.1
  have ctx := branchTargetEntry_ctx s entry same step.user step.off security.1 noTme
  have quiet := catchQuiet_of_off s entry step.off same
  obtain ⟨t, result⟩ := undefinedFaultRoute_takenE0 s entry target rec s.regs._PC 0
    rEl0 controls.1 routed ctx quiet
  have actual : AArch64_TakeException target rec s.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rw [← undefinedFaultRoute_agrees, routed] at result
    exact result
  have trapped' : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true := by
    rw [Bool.or_assoc, trapped, Bool.or_true]
  have handler : execHandler enc w ex s = AArch64_UndefinedFault () s := by
    simp only [execHandler, trapped', ite_true, bind, EStateM.bind, a64, Bool.false_eq_true, ite_false]
  have receipt := ((Iesb.takeException_observed target rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t actual).2
  have entryPhase : CycleExecReady entry := (cycleExecReady_iff entry).2
    ⟨stepReady_of_same same step, same.1 ▸ security⟩
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> simp
  have enables : target = EL2 → ∃ u, EL2Enabled () entry = .ok true u := by
    intro at2
    have enabled := undefTarget_el2 _ _ at2
    have query := el2Enabled_run entry
    rw [el2Enabled_congr s entry same.1 step.user.noAArch32Above.2.2, enabled] at query
    exact ⟨_, query⟩
  have epilogue : CycleEpilogueReady t := entry_epilogue_of_exec entryPhase receipt levels enables
  have hne : target ≠ 0#2 := by rcases levels with h | h <;> rw [h] <;> decide
  have hEL : t.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := receipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hElr : t.regs.bank_BitVec_64 (Exception.elrOf t.regs.PSTATE.EL) = s.regs._PC := by
    obtain ⟨q, d, _, helr, _⟩ := receipt
    rw [hEL]; exact helr
  refine ⟨t, by rw [handler, result], ?_, ?_, epilogue, hElr, vlow_of_entry ctx quiet actual (fun i => by rw [same.1])⟩
  · unfold ExceptionOutcomeFrom
    exact ⟨target, rec, s.regs._PC, 0, levels.elim .inl (fun h => .inr (.inl h)), by rw [hty]; rfl, hEL,
      Iesb.receipt_transport [] (List.nil_sublist _) target rec s.regs._PC 0 hne s entry t rA64
        (by rw [same.1]; rfl) same.2.1 same.2.2.1 receipt,
      fun h => by rw [hty] at h; cases h⟩
  · unfold EdscrOk
    rw [takeException_preserves_edscr target hne rec s.regs._PC 0 entry t ctx quiet actual, same.1]
    rcases kernel.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide

end

end IsaWitness.Std.Cycle.Proof
