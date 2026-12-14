/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.C
public import IsaWitness.ModelIface.Step.Interface.S3Prefix
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open Cycle UserView Exception
set_option autoImplicit false

variable {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {req : InterruptReq}

theorem FetchHyp.execReady (H : FetchHyp s c acc) : CycleExecReady s :=
  ⟨⟨H.ready.cfg.debugOff,
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
     H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
    H.ready.cfg.cycleReady, H.hnoReset⟩, H.nonSecure⟩

theorem reachFetch [hPrefix : IsaWitness.ModelIface.Step.S3Prefix.Facts]
    (H : FetchHyp s c acc) {s0 : State} (draw : cycleDraws s = .ok req s0)
    (poll : TakePendingInterrupts req s0 = .ok false t) :
    ∃ f drawn, ReachFetch s f drawn := by
  obtain ⟨u, drawn, v, f, reset, pre, addr⟩ :=
    hPrefix.partPrefix_step s H.execReady.1 req s0 t draw poll
  exact ⟨f, drawn, req, s0, t, u, v, draw, poll, reset, pre, addr⟩

theorem FetchHyp.interruptCfg (H : FetchHyp s c acc) (m : MatchesChipFull gb10 s.regs) :
    CycleInterruptEntryConfig s.regs := by
  obtain ⟨i, matchCore, _⟩ := m
  refine ⟨H.syncCfg.1, matchCore.2.2 _ _ ?_, H.syncCfg.2.1, matchCore.2.2 _ _ ?_⟩
  all_goals
    change (core i).implemented _ = _
    unfold core
    split <;> rfl

variable [irq : IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
  [sync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]

theorem pollReceipt (H : FetchHyp s c acc) (m : MatchesChipFull gb10 s.regs)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨entry, nmi, tme, ras⟩ := H.interruptCfg m
  rcases irq.takePendingInterrupts_transported_arch s req H.execReady.1.user
      H.ready.cfg.debugOff entry nmi tme ras (sync.edscrOk_of_off s H.ready.cfg.debugOff) with
    ⟨_, skip, _⟩ | ⟨u, el, rec, off, hit, kind, rest⟩
  · rw [taken] at skip
    cases skip
  · rw [taken] at hit
    cases hit
    refine ⟨el, rec, off, _, ?_, rfl, rest⟩
    rcases kind with h | h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
    · exact .inr (.inr (by rw [h]; rfl))

end IsaWitness.Std.SveV1
