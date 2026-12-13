/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryInterruptRoutes
import IsaWitness.ModelIface.Arch.Exception.Defs.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileOwner
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The model's six ordinary AArch64 interrupt cuts preserve the entry controls and record kind. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

omit hMF in
private noncomputable def classCheck (kind : Exception) : EntryContinuation :=
  fun _ r _ _ t => @ite _ (r.exceptype = kind ∧ r.pavalid = false) (Classical.propDecidable _)
    (.ok () t) (.error .Exit t)

omit hMF in
private def skipEntry : EntryContinuation := fun _ _ _ _ => pure ()

private theorem bind_congr_sail {α β : Type} (act : SailM α) {f g : α → SailM β}
    (h : ∀ a, f a = g a) : (act >>= f) = (act >>= g) := by rw [funext h]

private theorem syndrome_congr_sail {β : Type} (kind : Exception) {f g : ExceptionRecord → SailM β}
    (h : ∀ rec, rec.exceptype = kind → rec.pavalid = false → f rec = g rec) :
    (ExceptionSyndrome kind >>= f) = (ExceptionSyndrome kind >>= g) := by
  funext s
  obtain ⟨rec, t, hrs, ht, hPa⟩ : ∃ rec t, ExceptionSyndrome kind s = .ok rec t ∧
      rec.exceptype = kind ∧ rec.pavalid = false := ⟨_, _, rfl, rfl, rfl⟩
  simp only [bind, EStateM.bind, hrs, h rec ht hPa]

private theorem classCheck_ok {r : ExceptionRecord} {kind : Exception}
    (hk : r.exceptype = kind) (hp : r.pavalid = false) (el : BitVec 2)
    (ret : BitVec 64) (off : Int) : classCheck kind el r ret off = skipEntry el r ret off := by
  funext t
  simp only [classCheck, skipEntry, hk, hp, true_and, ite_true, pure_apply]

local macro "check_route_step" : tactic => `(tactic| first
  | solve | with_reducible rfl
  | solve | refine classCheck_ok (by assumption) (by assumption) _ _ _
  | with_reducible refine syndrome_congr_sail _ (fun _ _ _ => ?_)
  | with_reducible refine bind_congr_sail _ (fun _ => ?_)
  | split)

private theorem physicalIRQ_class :
    physicalIRQRoute (classCheck .Exception_IRQ) () = physicalIRQRoute skipEntry () := by
  unfold physicalIRQRoute
  repeat check_route_step

private theorem virtualSError_class :
    virtualSErrorRoute (classCheck .Exception_SError) () = virtualSErrorRoute skipEntry () := by
  unfold virtualSErrorRoute
  simp only [bind_assoc, ite_bind_eq, pure_bind]
  repeat check_route_step



omit hMF in
private def irqControlRegs (r : Regs) :=
  (r.PSTATE.EL, r.FeatureImpl, Register.__max_implemented_sveveclen.get r,
    Register.__max_implemented_smeveclen.get r)

omit hMF in
private def irqEntryControls (s : State) := irqControlRegs s.regs

private theorem liftRegsFrame {α : Type} {x : SailM α} (h : Preserves (fun s : State => s.regs) x) :
    Preserves irqEntryControls x := fun s => congrArg irqControlRegs (h s)

private theorem levelFrame (el : BitVec 2) : Preserves irqEntryControls (HaveEL el) := by
  intro s
  rw [IsaWitness.Std.Regime.haveEL_run]
  rfl

private theorem featureFrame (f : Feature) : Preserves irqEntryControls (IsFeatureImplemented f) :=
    by
  intro s
  rw [feature_run]
  rfl

private theorem assertFrame (b : Bool) (message : String) :
    Preserves irqEntryControls (ArmFull.assert b message) := by
  cases b <;> intro s <;> rfl

private theorem thisAddrFrame : Preserves irqEntryControls (ThisInstrAddr 64) := by
  intro s
  rw [thisInstrAddr_run]
  rfl

local macro "interrupt_frame_step" : tactic => `(tactic| first
  | with_reducible refine bind_preserves _ _ _ ?_ (fun _ => ?_)
  | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
  | with_reducible exact levelFrame _
  | with_reducible exact featureFrame _
  | with_reducible exact assertFrame _ _
  | with_reducible exact thisAddrFrame
  | with_reducible exact liftRegsFrame Iesb.el2Enabled_regs
  | with_reducible exact liftRegsFrame (Iesb.elUsingAArch32_regs _)
  | assumption
  | solve | intro s; rfl)

private theorem isInHostFrame : Preserves irqEntryControls (IsInHost ()) := by
  simp only [IsInHost, ELIsInHost, HaveVirtHostExt, Bind.bind]
  repeat interrupt_frame_step

private theorem clearVirtualSErrorFrame : Preserves irqEntryControls (ClearPendingVirtualSError ())
    := by
  simp only [ClearPendingVirtualSError, HCR_read, HCR_write, Bind.bind]
  repeat interrupt_frame_step

private theorem serrorEdgeFrame : Preserves irqEntryControls (IsSErrorEdgeTriggered ()) := by
  simp only [IsSErrorEdgeTriggered, HaveDoubleFaultExt, Bind.bind]
  repeat interrupt_frame_step

source_projection_frame physicalSyndrome_regs : fun esb : Bool => AArch64_PhysicalSErrorSyndrome esb
  using (fun s : State => s.regs)

private theorem irqEntry_keeps : Preserves irqEntryControls (physicalIRQRoute skipEntry ()) := by
  have host := isInHostFrame
  simp only [physicalIRQRoute, skipEntry, Bind.bind]
  repeat interrupt_frame_step

private theorem virtualSErrorEntry_keeps : Preserves irqEntryControls (virtualSErrorRoute skipEntry
    ()) := by
  have clear := clearVirtualSErrorFrame
  simp only [virtualSErrorRoute, skipEntry, Bind.bind]
  repeat interrupt_frame_step


private theorem virtualIRQ_class :
    virtualIRQRoute (classCheck .Exception_IRQ) () = virtualIRQRoute skipEntry () := by
  unfold virtualIRQRoute
  repeat check_route_step

private theorem physicalFIQ_class :
    physicalFIQRoute (classCheck .Exception_FIQ) () = physicalFIQRoute skipEntry () := by
  unfold physicalFIQRoute
  repeat check_route_step

private theorem virtualFIQ_class :
    virtualFIQRoute (classCheck .Exception_FIQ) () = virtualFIQRoute skipEntry () := by
  unfold virtualFIQRoute
  repeat check_route_step

private theorem physicalSError_class (esb : Bool) :
    physicalSErrorRoute (classCheck .Exception_SError) esb = physicalSErrorRoute skipEntry esb := by
  unfold physicalSErrorRoute
  repeat check_route_step

private theorem virtualIRQ_keeps : Preserves irqEntryControls (virtualIRQRoute skipEntry ()) := by
  simp only [virtualIRQRoute, skipEntry, Bind.bind]
  repeat interrupt_frame_step

private theorem physicalFIQ_keeps : Preserves irqEntryControls (physicalFIQRoute skipEntry ()) := by
  have host := isInHostFrame
  simp only [physicalFIQRoute, skipEntry, Bind.bind]
  repeat interrupt_frame_step

private theorem virtualFIQ_keeps : Preserves irqEntryControls (virtualFIQRoute skipEntry ()) := by
  simp only [virtualFIQRoute, skipEntry, Bind.bind]
  repeat interrupt_frame_step

private theorem physicalSError_keeps (esb : Bool) :
    Preserves irqEntryControls (physicalSErrorRoute skipEntry esb) := by
  have host := isInHostFrame
  have syndrome := liftRegsFrame (physicalSyndrome_regs esb)
  have edge := serrorEdgeFrame
  simp only [physicalSErrorRoute, skipEntry, Bind.bind]
  repeat interrupt_frame_step

theorem ordinaryInterruptCaller_irq (virtual esb : Bool) :
    ordinaryInterruptCaller .Exception_IRQ virtual esb =
      (if virtual then AArch64_TakeVirtualIRQException () else AArch64_TakePhysicalIRQException ())
          := by
  unfold ordinaryInterruptCaller
  rfl

theorem ordinaryInterruptCaller_fiq (virtual esb : Bool) :
    ordinaryInterruptCaller .Exception_FIQ virtual esb =
      (if virtual then AArch64_TakeVirtualFIQException () else AArch64_TakePhysicalFIQException ())
          := by
  unfold ordinaryInterruptCaller
  rfl

theorem ordinaryInterruptCaller_serror (virtual esb : Bool) :
    ordinaryInterruptCaller .Exception_SError virtual esb =
      (if virtual then AArch64_TakeVirtualSErrorException () else
          AArch64_TakePhysicalSErrorException esb) := by
  unfold ordinaryInterruptCaller
  rfl

theorem ordinaryInterruptRoute_agrees (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError) :
    ordinaryInterruptRoute kind virtual esb AArch64_TakeException = ordinaryInterruptCaller kind
        virtual esb := by
  rcases supported with rfl | rfl | rfl <;> cases virtual <;>
    simp only [ordinaryInterruptRoute, ordinaryInterruptCaller, Bool.false_eq_true, ite_false,
        ite_true,
      physicalIRQRoute, virtualIRQRoute, physicalFIQRoute, virtualFIQRoute, physicalSErrorRoute,
          virtualSErrorRoute,
      AArch64_TakePhysicalIRQException, AArch64_TakeVirtualIRQException,
          AArch64_TakePhysicalFIQException,
      AArch64_TakeVirtualFIQException, AArch64_TakePhysicalSErrorException,
          AArch64_TakeVirtualSErrorException]

private theorem ordinaryInterrupt_check (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError) :
    ordinaryInterruptRoute kind virtual esb (classCheck kind) =
      ordinaryInterruptRoute kind virtual esb skipEntry := by
  rcases supported with rfl | rfl | rfl <;> cases virtual <;>
    simp only [ordinaryInterruptRoute, Bool.false_eq_true, ite_false, ite_true,
      physicalIRQ_class, virtualIRQ_class, physicalFIQ_class, virtualFIQ_class,
      physicalSError_class, virtualSError_class]

private theorem ordinaryInterrupt_keeps (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError) :
    Preserves irqEntryControls (ordinaryInterruptRoute kind virtual esb skipEntry) := by
  rcases supported with rfl | rfl | rfl <;> cases virtual <;>
    simp only [ordinaryInterruptRoute, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    first
    | exact irqEntry_keeps
    | exact virtualIRQ_keeps
    | exact physicalFIQ_keeps
    | exact virtualFIQ_keeps
    | exact physicalSError_keeps esb
    | exact virtualSErrorEntry_keeps

theorem ordinaryInterrupt_route_facts (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (source entry : State) (el : BitVec 2) (record : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual esb next source = next el record ret off entry) :
    entry.regs.PSTATE.EL = source.regs.PSTATE.EL ∧ entry.regs.FeatureImpl = source.regs.FeatureImpl
        ∧
      Register.__max_implemented_sveveclen.get entry.regs = Register.__max_implemented_sveveclen.get
          source.regs ∧
      Register.__max_implemented_smeveclen.get entry.regs = Register.__max_implemented_smeveclen.get
          source.regs ∧
      record.exceptype = kind ∧ record.pavalid = false := by
  classical
  have hs := routed skipEntry
  have ht := routed (classCheck kind)
  rw [ordinaryInterrupt_check kind virtual esb supported, hs] at ht
  have recordShape : record.exceptype = kind ∧ record.pavalid = false := by
    by_cases h : record.exceptype = kind ∧ record.pavalid = false
    · exact h
    · simp [classCheck, skipEntry, h, pure_apply] at ht
  have key := ordinaryInterrupt_keeps kind virtual esb supported source
  rw [hs] at key
  change irqEntryControls entry = irqEntryControls source at key
  have hKey : entry.regs.PSTATE.EL = source.regs.PSTATE.EL ∧
      entry.regs.FeatureImpl = source.regs.FeatureImpl ∧
      Register.__max_implemented_sveveclen.get entry.regs = Register.__max_implemented_sveveclen.get
          source.regs ∧
      Register.__max_implemented_smeveclen.get entry.regs = Register.__max_implemented_smeveclen.get
          source.regs := by
    simpa only [irqEntryControls, irqControlRegs, Prod.mk.injEq] using key
  exact ⟨hKey.1, hKey.2.1, hKey.2.2.1, hKey.2.2.2, recordShape⟩


theorem EntryLivenessConfig.congr {a b : Regs}
    (features : b.FeatureImpl = a.FeatureImpl)
    (sve : Register.__max_implemented_sveveclen.get b = Register.__max_implemented_sveveclen.get a)
    (sme : Register.__max_implemented_smeveclen.get b = Register.__max_implemented_smeveclen.get a)
    (cfg : EntryLivenessConfig a) : EntryLivenessConfig b := by
  obtain ⟨aa64, noAa32El0, noAbove, noSME, noRME, noPFAR, noBRBE, noGCS, vector⟩ := cfg
  refine EntryLivenessConfig.intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [featureAt, features] using aa64
  · simpa only [featureAt, features] using noAa32El0
  · simpa only [noAArch32Above, featureAt, features] using noAbove
  · simpa only [featureAt, features] using noSME
  · simpa only [featureAt, features] using noRME
  · simpa only [featureAt, features] using noPFAR
  · simpa only [featureAt, features] using noBRBE
  · simpa only [featureAt, features] using noGCS
  · have vlen : maximumNonStreamingVectorLength b = maximumNonStreamingVectorLength a := by
      unfold maximumNonStreamingVectorLength
      rw [show featureAt b .FEAT_SME_FA64 = featureAt a .FEAT_SME_FA64 by
          simp only [featureAt, features],
          sve, sme]
    unfold ImplementationParametersWellFormed at vector ⊢
    rw [vlen, sme, show featureAt b .FEAT_SME = featureAt a .FEAT_SME by
        simp only [featureAt, features]]
    exact vector

/-- The stock AArch64 interrupt caller reaches ExceptionTaken on a routed ordinary-entry cut. -/
theorem ordinaryInterrupt_taken (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (s entry : State) (el : BitVec 2) (record : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (cfg : EntryLivenessConfig s.regs) (el0 : s.regs.PSTATE.EL = EL0)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual esb next s = next el record ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, ordinaryInterruptCaller kind virtual esb s = .error (.User (.Error_ExceptionTaken ())) t :=
        by
  obtain ⟨hEl, hf, sve, sme, hKind, hPA⟩ :=
    ordinaryInterrupt_route_facts kind virtual esb supported s entry el record ret off routed
  have hk : EntryLivenessKind record.exceptype := by
    rw [hKind, entryLivenessKind_iff]
    rcases supported with rfl | rfl | rfl <;> simp
  have hLength : EntryReportReadsLength record.exceptype → entry.regs.«__ThisInstrEnc» ≠ .__T16 :=
      by
    rw [hKind, entryReportReadsLength_iff]
    rcases supported with rfl | rfl | rfl <;> simp
  obtain ⟨t, ht⟩ := takeException_el0_taken el record ret off entry ctx quiet (hEl.trans el0)
    (EntryLivenessConfig.congr hf sve sme cfg) (EntryLivenessRecord.intro hk hLength hPA)
  exact ⟨t, by rw [← ordinaryInterruptRoute_agrees kind virtual esb supported, routed, ht]⟩

theorem ordinaryInterruptCaller_mem (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError) :
    ordinaryInterruptCaller kind virtual esb ∈ interruptEntries esb := by
  rcases supported with
      rfl | rfl | rfl <;> cases virtual <;> simp [interruptEntries, ordinaryInterruptCaller]


end IsaWitness.Std.Exception

