/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Proof.S3InterruptTransport
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3InterruptTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-!
# S3 Part (a1): `PartInterrupt`

Discharges `PartInterrupt` from `S3Parts` by composing `cycleDraws` (which preserves
`regs`, `mem`, `tags`, `eventState`) with `S3InterruptTransport.takePendingInterrupts_transported`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem cycleExecReady_of_hyp {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc) : CycleExecReady s :=
  ⟨{ off := H.ready.cfg.debugOff
     user :=
       { el0 := H.ready.el0
         aarch64 := H.ready.aarch64
         aa64el0 := H.ready.aa64el0
         noAArch32Above := H.ready.noAArch32Above
         securityEncoding := H.ready.securityEncoding
         pmuCounters := H.ready.census.pmuCounters }
     cycle := H.ready.cfg.cycleReady
     btt := H.hnoReset },
   H.nonSecure⟩

private theorem edscrOk_of_off {s : State} (hoff : Debug.Off s) : EdscrOk s := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  have hwEq : w = Exception.edscrB s.regs := by
    obtain ⟨u, hu, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
    rw [Exception.edscr_read_run] at hu
    injection hu with h _
    exact h.symm
  rw [hwEq] at hst
  have h06 : (Exception.edscrB s.regs).extractLsb' 0 6 = (Register._EDSCR.get s.regs).extractLsb' 0 6 := by
    unfold Exception.edscrB
    change (Sail.BitVec.updateSubrange (s.regs.bank_BitVec_32 ._EDSCR) 30 29 _).extractLsb' 0 6 = _
    have hlt : ∀ (a : BitVec 32) (b : BitVec 2),
        (Sail.BitVec.updateSubrange a 30 29 b).extractLsb' 0 6 = a.extractLsb' 0 6 := by
      intro a b; ext i hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        simp (config := {decide := true}) [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
          BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
    exact hlt _ _
  unfold EdscrOk
  rw [← h06, List.mem_cons, List.mem_singleton]
  rcases hst with h1 | h2
  · exact Or.inl (by simpa [_get_EDSCR_Type_STATUS, Sail.BitVec.extractLsb, BitVec.extractLsb] using h1)
  · exact Or.inr (by simpa [_get_EDSCR_Type_STATUS, Sail.BitVec.extractLsb, BitVec.extractLsb] using h2)

private theorem cycleDraws_same (s : State) :
    ∃ req s0, cycleDraws s = .ok req s0 ∧ Drive.Same s s0 := by
  unfold cycleDraws undefined_InterruptReq
  simp only [bind, EStateM.bind, PreSail.undefined_bool_at, PreSail.chooseAt,
    EStateM.get, get, getThe, MonadStateOf.get, halted_run, pure, EStateM.pure]
  exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem interruptCatch_taken (req : InterruptReq) (k : SailM Unit) {s0 t : State}
    (h : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t) :
    interruptCatch req k s0 = .ok () t := by
  unfold interruptCatch
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, bind, EStateM.bind, h]
  rfl

/-- **S3 Part (a1)**: `PartInterrupt` discharged from `cycleDraws_same` and
`S3InterruptTransport.takePendingInterrupts_transported`. -/
theorem s3_partInterrupt : PartInterrupt := by
  intro inv s c acc H
  obtain ⟨req, s0, hdraws, hsame⟩ := cycleDraws_same s
  refine ⟨req, s0, hdraws, ?_⟩
  have hExec0 : CycleExecReady s0 := cycleExecReady_of_same (cycleExecReady_of_hyp H) hsame
  have hInt0 : CycleInterruptEntryConfig s0.regs := hsame.1 ▸ H.intCfg
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hsame.1]; exact edscrOk_of_off H.ready.cfg.debugOff
  rcases takePendingInterrupts_transported s0 req hExec0 hInt0 hEdscr0 with
    ⟨s1, htpi, _⟩ | ⟨t, el, rec, off, cls, htpi, hcls, hkind, hel, helT, hrec0, hnoFar, hEdscrT⟩
  · exact Or.inr ⟨s1, htpi⟩
  · refine Or.inl (fun k => ⟨t, interruptCatch_taken req k htpi, cls, hcls, ?_, hEdscrT⟩)
    rw [interruptOutcome_iff]
    have helNe : el ≠ 0#2 := by
      rcases hel with rfl | rfl | rfl <;> decide
    refine ⟨el, rec, s.regs._PC, off, hel, hkind, helT, ?_, fun hf => by rw [hnoFar] at hf; cases hf⟩
    obtain ⟨q, d, hq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec0
    refine ⟨q, d, ?_, ?_, h2, ?_, h4, h5, ?_, h7.trans hsame.2.1, h8.trans hsame.2.2.1⟩
    · exact Iesb.reads_transport q el rec off helNe s0 s H.ready.aarch64 (by rw [hsame.1]) hq
    · rwa [hsame.1] at h1
    · rwa [hsame.1] at h3
    · rwa [hsame.1] at h6


end

end IsaWitness.Std.Cycle.Proof
