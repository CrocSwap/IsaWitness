/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Arch.Interface.S3Esb
import IsaWitness.Cycle.Proof.S3V2.TakenInv

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.HintEsb
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

private theorem answers_same {α : Type} {q : SailM α} {s t : State} {v : α}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) (he : t.events = s.events)
    (h : Debug.Answers q s v) : Debug.Answers q t v :=
  fun u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩

private theorem execW_same_ev [hEsb : IsaWitness.ModelIface.Arch.S3Esb.Facts]
    {sX s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (he : t.events = s.events) (h : IsaWitness.Std.Cycle.Proof.ExecW sX s) :
    IsaWitness.Std.Cycle.Proof.ExecW sX t := by
  obtain ⟨hCER, hEF, hKMC, hIT, hCfg, hTI⟩ := h
  obtain ⟨⟨hOff, hUser, hCyc, hBtt⟩, hNS⟩ := (cycleExecReady_iff s).1 hCER
  have hOff' : Debug.Off t :=
    ⟨hr ▸ hOff.mdscr,
     ⟨let ⟨w, ha, h1, h2, h3⟩ := hOff.noHalt.edscr
      ⟨w, answers_same hr hm ht he ha, h1, h2, h3⟩,
      answers_same hr hm ht he hOff.noHalt.edeccr,
      hr ▸ hOff.noHalt.edecr⟩,
     answers_same hr hm ht he hOff.speOff,
     hr ▸ hOff.speIdle,
     hr ▸ answers_same hr hm ht he hOff.brbeOff⟩
  have hUser' : Debug.UserCtx t :=
    ⟨hr ▸ hUser.el0, hr ▸ hUser.aarch64, hr ▸ hUser.noAArch32Above,
     hr ▸ hUser.securityEncoding, hr ▸ hUser.aa64el0, hr ▸ hUser.pmuCounters⟩
  have hCER' : CycleExecReady t :=
    (cycleExecReady_iff t).2 ⟨⟨hOff', hUser', hr ▸ hCyc, hr ▸ hBtt⟩, hr ▸ hNS⟩
  exact ⟨hCER', hr ▸ hEF, hr ▸ hKMC, hr ▸ hIT,
    fun va => (hEsb.cfgAt_regs_only s t va hr).trans (hCfg va),
    IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' hm ht hTI⟩

/-- Discharge of `S3V2Top.Leaves.hintEsbCall_runOK2` via `Arch.S3Esb.Facts` (C9-clean). -/
theorem hintEsbCall_runOK2_proved [IsaWitness.ModelIface.Arch.S3Esb.Facts] :
    IsaWitness.Std.Cycle.Proof.S3V2F.hintEsbCall_runOK2 := by
  intro W sX u hI hCfg hA hV hInt
  have hReady := (cycleExecReady_iff u).1 hI.1.1.1
  obtain ⟨t, h, hr, hm, ht, he⟩ := IsaWitness.ModelIface.Arch.S3Esb.Facts.esb_hint_run
    hReady.1.user hReady.1.off hReady.2.1 hCfg.2.1 hCfg.2.2.1 hA hV hInt
  have hrun : (Call.userSys (.hint .SystemHintOp_ESB)).run u = .ok () t := h
  rw [hrun]
  exact execW_same_ev hr hm ht he hI.1.1

end IsaWitness.Cycle.Proof.S3V2.HintEsb
