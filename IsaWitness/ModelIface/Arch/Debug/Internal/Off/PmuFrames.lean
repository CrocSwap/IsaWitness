/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

section
set_option maxHeartbeats 8000000
source_footprint_frame pmu2_amb : fun (ev : BitVec 16) (n idx : Int) =>
  PMUEvent__2 ev n idx using ambOut
source_projection_frame pmu2_mem : fun (ev : BitVec 16) (n idx : Int) =>
  PMUEvent__2 ev n idx using memOut
source_projection_frame cnt_mem : fun (n : Nat) => CountPMUEvents n using memOut
source_projection_frame pmu2_facts : fun (ev : BitVec 16) (n idx : Int) =>
  PMUEvent__2 ev n idx using factsOut
end

theorem cycleAmbient_pairwise :
    CycleAmbient.Pairwise (fun l l' => UserView.LocAlg.overlap l l' = false) := by decide

theorem restore_trans {s t u : Regs} (h1 : Footprint.restore CycleAmbient s t = s)
    (h2 : Footprint.restore CycleAmbient t u = t) : Footprint.restore CycleAmbient s u = s := by
  rw [← Exception.restore_restore CycleAmbient cycleAmbient_pairwise s t u, h2, h1]

theorem quietAt_refl (s : State) : QuietAt s s := ⟨rfl, rfl, rfl, Exception.restore_self _ _⟩

theorem quietAt_trans {s u v : State} (h1 : QuietAt s u) (h2 : QuietAt u v) : QuietAt s v :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   restore_trans h1.2.2.2 h2.2.2.2⟩

theorem quietAt_of_frames {u v : State} (ha : ambOut v = ambOut u) (hm : memOut v = memOut u) :
    QuietAt u v := by
  have hp := cycleAmbient_pairwise
  unfold ambOut at ha
  unfold memOut at hm
  refine ⟨congrArg Prod.fst hm, congrArg (fun x => x.2.1) hm, congrArg (fun x => x.2.2) hm, ?_⟩
  rw [← Exception.restore_restore CycleAmbient hp u.regs default v.regs, ha,
    Exception.restore_restore CycleAmbient hp, Exception.restore_self]

theorem quietAt_ite {s : State} {c : Prop} [Decidable c] {a b : State}
    (ha : QuietAt s a) (hb : QuietAt s b) : QuietAt s (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem qr_of_qre_unit {P : State → Prop}
    {r : EStateM.Result (Sail.Error ArmFull.exception) State Unit}
    (h : QRE (fun _ t => P t) r) : QR P r () := by
  obtain ⟨b, t, rfl, h⟩ := h
  exact ⟨t, rfl, h⟩

theorem qre_loop {β : Type} {K : β → State → Prop} (P : State → Prop) {range : IntRange}
    {init : β} {body : (i : Int) → i ∈ range → β → SailM (ForInStep β)} {st : State} (hs : P st)
    (hb : ∀ i m v t, P t → QRE (fun _ t' => P t') (body i m v t)) (hk : ∀ b t, P t → K b t) :
    QRE K (nativeIntRangeLoop range init body st) := by
  obtain ⟨r, f, hr, hf⟩ := nativeIntRangeLoop_ok P range init body
    (fun i m v t hp => by obtain ⟨b, t', h, h'⟩ := hb i m v t hp; exact ⟨b, t', h, h'⟩) st hs
  exact ⟨r, f, hr, hk r f hf⟩

theorem PmuFacts.of_userCtx {s : State} (hu : UserCtx s) : PmuFacts s.regs :=
  ⟨hu.el0, hu.aarch64, hu.noAArch32Above.1, hu.noAArch32Above.2.1, hu.noAArch32Above.2.2,
   hu.aa64el0,
   hu.pmuCounters.1, hu.pmuCounters.2, hu.securityEncoding⟩

theorem PmuFacts.congr {u v : State} (h : factsOut v = factsOut u) (hu : PmuFacts u.regs) :
    PmuFacts v.regs := by
  unfold factsOut at h
  have hp : v.regs.PSTATE = u.regs.PSTATE := congrArg Prod.fst h
  have hfe : v.regs.FeatureImpl = u.regs.FeatureImpl := congrArg (fun x => x.2.1) h
  have hb : v.regs.bank_Int = u.regs.bank_Int := congrArg (fun x => x.2.2.1) h
  have hs : Register.SCR_EL3.get v.regs = Register.SCR_EL3.get u.regs :=
    congrArg (fun x => x.2.2.2) h
  obtain ⟨e0, r0, f1, f2, f3, f4, c0, c1, sec⟩ := hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (rw [hp]; assumption) | (rw [hfe]; assumption) | (rw [hb]; assumption) | skip
  simp only [SecurityEncodingValid, effectiveSCR_EL3_NS, rmeEL3, featureAt, hs, hfe] at sec ⊢
  exact sec

end IsaWitness.Std.Debug.Off
