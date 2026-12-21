/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedQuantities
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.EventsPrefix
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Abort
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Call
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Physical

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.SveV1
open Leak Leak.TypedMem Regime
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem noTagL [IsaWitness.ModelIface.Step.StepFacts] {s : State} (acc : AccessDescriptor)
    (h : featureAt s.regs .FEAT_MTE2 = false) :
    (do pure ((← HaveMTE2Ext ()) && acc.tagchecked) : SailM Bool) s = .ok false s := by
  rw [bind_okS (show HaveMTE2Ext () s = .ok false s by rw [HaveMTE2Ext, feature_run, h])]
  simp only [Bool.false_and]
  rfl

theorem loadSingleError [IsaWitness.ModelIface.Step.StepFacts]
    {x s t : State} {va : BitVec 64} {acc : AccessDescriptor} {e : exception}
    (exec : ExecW x s) (kind : acc.acctype = .AccessType_SVE)
    (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (spe : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ u : State, u.regs = s.regs → u.mem = s.mem →
      ∃ ad m, AArch64_TranslateAddress va acc true 1 u = .ok ad m ∧
        m.regs = s.regs ∧ EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
        (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) ∧
        (IsFault ad = false → NormalWB ad.memattrs ∧
          Translate.isMMIO ad.paddress.address.toNat = false ∧
          ∃ v, m.mem.get? ad.paddress.address.toNat = some v))
    (h : AArch64_MemSingle_read__1 va 1 acc true false s = .error (.User e) t) :
    e = .Error_ExceptionTaken () ∧ SveAbortTrace va acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false ∧ EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = [] := by
  unfold AArch64_MemSingle_read__1 at h
  have sizeOk : ArmFull.assert
      ((1 == 1) || ((1 == 2) || ((1 == 4) || ((1 == 8) || (1 == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := by rfl
  rw [bind_okS sizeOk] at h
  obtain ⟨_, u, draw, fr⟩ := FrameOk.bind (FrameOk.occ 1631)
    (fun l => FrameOk.map (Sail.BitVec.castWidth (m := 8))
      (FrameOk.undefBvAt l (Sail.Int.toNatChecked ((1 : Int) * 8)))) s
  have on : HaveLSE2Ext () u = .ok true u := by
    rw [HaveLSE2Ext, feature_run, fr.1, lse]
  have q : AllInAlignedQuantity va 1 16 u = .ok true u := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((1 : Int) ≤b 16) _ u = .ok () u by rfl)]
    exact congrArg (fun b => EStateM.Result.ok b u) (quantity_of_byte va)
  erw [bind_okS draw] at h
  dsimp only at h
  rw [bind_okS on] at h
  simp only [↓reduceIte] at h
  have gate : (do
      let b ← AllInAlignedQuantity va 1 16
      ArmFull.assert b "sail-inputs/03-v8_base.sail:27991.54-27991.55") u = .ok () u := by
    rw [bind_okS q]
    rfl
  erw [bind_okS gate] at h
  have tag := noTagL (s := u) acc (fr.1 ▸ mte)
  obtain ⟨ad, m, tr, rm, pref, quiet, fault, good⟩ := walk u fr.1 fr.2.1
  erw [bind_okS tag] at h
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  erw [bind_okS tr] at h
  cases f : IsFault ad
  · obtain ⟨wb, off, v, backed⟩ := good f
    have tme : HaveTME () m = .ok false m := by
      rw [HaveTME, feature_run, rm, exec.2.1.1.2.1]
    have sp : ArmFull.readReg Register.SPESampleInFlight m = .ok false m := by
      change EStateM.Result.ok (Register.SPESampleInFlight.get m.regs) m = _
      rw [rm, spe]
    simp only [f, Bool.false_eq_true, ↓reduceIte] at h
    rw [bind_okS tme] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [bind_okS (noTagL acc (rm ▸ mte))] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [bind_okS sp] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, w, draw2, fw⟩ := FrameOk.bind (FrameOk.occ 1632) FrameOk.undefBool m
    erw [bind_okS draw2] at h
    simp only [wb.1, wb.2.1, wb.2.2] at h
    simp at h
    obtain ⟨l, y, occ, fy⟩ := FrameOk.occ 1633 w
    obtain ⟨_, z, draw3, fz⟩ := FrameOk.undefPMRS l y
    erw [bind_okS occ, bind_okS draw3] at h
    have phys := physicalLoad ad acc none z v kind off
      (by rw [fz.2.1, fy.2.1, fw.2.1]; exact backed)
    rw [bind_okS phys] at h
    cases h
  · obtain ⟨shape, access⟩ := fault f
    obtain ⟨last, abort, ev, _, trace, idle⟩ :=
      byteAbortEntry (va := va) exec kind rm shape access
    simp only [f, ↓reduceIte, bind, EStateM.bind, abort] at h
    cases h
    refine ⟨rfl, trace, idle, ?_, ?_⟩
    · exact ((EventsPrefix.of_eq fr.2.2.1).trans pref).trans
        (by exact ⟨[.takeException (some ad.fault)], by simp [ev]⟩)
    · have tail : EventsPrefix m t :=
        ⟨[.takeException (some ad.fault)], by simp [ev]⟩
      have eq : eventDelta s t = eventDelta u t := by simp [eventDelta, fr.2.2.1]
      rw [eq, pref.eventDelta_append tail, dataVATraceV3_append, quiet,
        eventDelta_of_append (δ := [.takeException (some ad.fault)]) (by simp [ev])]
      rfl


theorem loadAbortCut [IsaWitness.ModelIface.Step.StepFacts]
    {x s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    (h : ExecW x s) (kind : acc.acctype = .AccessType_SVE)
    (trace : SveAbortTrace va acc s.regs t) :
    ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord),
      before.regs = s.regs ∧ Exception.Iesb.EntryCtx el before ∧ Exception.CatchQuiet before ∧
      AArch64_TakeException el rec s.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨fault, u, _, _, _, _, regs, shape, access, abort, _⟩ := trace
  have ready := h.2.1
  have not16 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [ready.2]; intro e; cases e
  obtain ⟨el, rec, entry, last, _, _, same, _, _, _, ctx, quiet, take, run, _⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s u va fault h.1
      ready.1.1 ready.1.2.1 ready.1.2.2 not16 regs shape (by rw [access, kind]; rfl)
  rw [abort] at run
  cases run
  rw [regs] at take
  exact ⟨entry, el, rec, same, ctx, quiet, take⟩

end IsaWitness.Std.SveV1
