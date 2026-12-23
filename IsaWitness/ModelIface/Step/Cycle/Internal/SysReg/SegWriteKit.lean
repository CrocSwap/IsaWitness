/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.SegKit
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03B
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.Base.Export.HostRegime

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysRegW

namespace IsaWitness.ModelIface.Step.SysReg
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

/-- Extra `GapCtx`-derived register invariants needed by Write0..7 segments. -/
structure SysRegWriteExtra (W : Footprint) (sX : State) : Prop where
  hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs
  hwriteCtx : ∀ s, ExecInvW W sX s → S3SysRegW.SysRegWriteCtx s
  hel3 : ∀ s, ExecInvW W sX s → haveEL s.regs EL3 = true
  htdcc : ∀ s, ExecInvW W sX s →
    _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get s.regs) = 1#1
  hpien : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1

private theorem execW_of_frame_w {sX s : State} (L : List Loc) (f : Regs → Regs)
    (hFr : Footprint.Frames L f)
    (hRd : ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ L, LocAlg.overlap l l' = false)
    (hTr : ∀ l ∈ ArchFacts.translationControlLocs, ∀ l' ∈ L, LocAlg.overlap l l' = false)
    (hBtt : BttNotReset s.regs → BttNotReset (f s.regs))
    (hEF : ExecFrame s.regs → ExecFrame (f s.regs))
    (hKmc : KernelMaintainedCfg s.regs → KernelMaintainedCfg (f s.regs))
    (hIT : Register.ShouldAdvanceIT.get (f s.regs) = Register.ShouldAdvanceIT.get s.regs)
    (hW : ExecW sX s) :
    ExecW sX { s with regs := f s.regs } := by
  obtain ⟨hCER, hEF0, hKmc0, hIT0, hCfg0, hTI⟩ := hW
  have hCER' : CycleExecReady { s with regs := f s.regs } :=
    hES.cycleExecReady_frames_value L f hFr s hRd (hBtt hCER.1.btt) hCER
  have hCfg' : ∀ va, Translate.cfgAt { s with regs := f s.regs } va = Translate.cfgAt sX va :=
    fun va => by
      have hag : Agree ArchFacts.translationControlLocs s.regs (f s.regs) :=
        hES.agree_of_disjoint hFr hTr s.regs
      exact (ArchFacts.cfgAtControlLocal s _ va hag).trans (hCfg0 va)
  exact ⟨hCER', hEF hEF0, hKmc hKmc0, hIT.trans hIT0, hCfg', hTI⟩

private theorem nzcv_disj_rd :
    ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs,
      LocAlg.overlap l .nzcv = false := by decide

private theorem nzcv_disj_tr :
    ∀ l ∈ ArchFacts.translationControlLocs,
      LocAlg.overlap l .nzcv = false := by decide

private theorem daif_disj_rd :
    ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs,
      ∀ l' ∈ ([.pstate .D, .pstate .A, .pstate .I, .pstate .F] : List Loc),
        LocAlg.overlap l l' = false := by decide

private theorem daif_disj_tr :
    ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ l' ∈ ([.pstate .D, .pstate .A, .pstate .I, .pstate .F] : List Loc),
        LocAlg.overlap l l' = false := by decide

private theorem fpcr_disj_rd :
    ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs,
      LocAlg.overlap l (.field .FPCR) = false := by decide

private theorem fpcr_disj_tr :
    ∀ l ∈ ArchFacts.translationControlLocs,
      LocAlg.overlap l (.field .FPCR) = false := by decide

private theorem fpsr_disj_rd :
    ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs,
      LocAlg.overlap l (.field .FPSR) = false := by decide

private theorem fpsr_disj_tr :
    ∀ l ∈ ArchFacts.translationControlLocs,
      LocAlg.overlap l (.field .FPSR) = false := by decide

private theorem timer_disj_rd :
    ∀ k ∈ w03TimerKeys,
      ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs,
        LocAlg.overlap l (.bBitVec_64 k) = false := by decide

private theorem timer_disj_tr :
    ∀ k ∈ w03TimerKeys,
      ∀ l ∈ ArchFacts.translationControlLocs,
        LocAlg.overlap l (.bBitVec_64 k) = false := by decide

private theorem frames_nzcv (n z c v : BitVec 1) :
    Footprint.Frames [.nzcv]
      (fun r => { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } }) := by
  intro r; cases r with | mk _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem frames_daif (d a i f : BitVec 1) :
    Footprint.Frames [.pstate .D, .pstate .A, .pstate .I, .pstate .F]
      (fun r => { r with PSTATE := { r.PSTATE with D := d, A := a, I := i, F := f } }) := by
  intro r; cases r with | mk _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem frames_fpcr (v : BitVec 64) :
    Footprint.Frames [.field .FPCR] (fun r => Register.FPCR.set v r) := by
  intro r; cases r; rfl

private theorem frames_fpsr (v : BitVec 64) :
    Footprint.Frames [.field .FPSR] (fun r => Register.FPSR.set v r) := by
  intro r; cases r; rfl

private theorem frames_b64_w (k : Bank_BitVec_64) (v : BitVec 64) :
    Footprint.Frames [.bBitVec_64 k] (fun r => (Regs.ref_BitVec_64 k).set v r) := by
  intro r; cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy, Regs.ref_BitVec_64]
  congr 1; funext j
  by_cases h : j = k <;> simp [RegMap.set, h]

private theorem kmc_nzcv (r : Regs) (n z c v : BitVec 1) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } } := by
  refine ⟨fun a ha => ?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have heq : a.holds { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } } =
      a.holds r := by
    cases a with
    | pstate pf bv => cases pf <;> rfl
    | _ => rfl
  rw [heq]; exact h.atoms a ha

private theorem kmc_daif (r : Regs) (d a i f : BitVec 1) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg { r with PSTATE := { r.PSTATE with D := d, A := a, I := i, F := f } } := by
  refine ⟨fun at0 ha => ?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have hall : kernelMaintainedCfgAtoms.all (fun x => match x with
      | .pstate pf _ => pf != .D && pf != .A && pf != .I && pf != .F | _ => true) = true := by
    decide
  have heq : at0.holds { r with PSTATE := { r.PSTATE with D := d, A := a, I := i, F := f } } =
      at0.holds r := by
    cases at0 with
    | pstate pf bv =>
      have hm := List.all_eq_true.mp hall _ ha
      cases pf <;> first | (simp at hm; done) | rfl
    | _ => rfl
  rw [heq]; exact h.atoms at0 ha

private theorem kmc_fpcr (r : Regs) (v : BitVec 64) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg (Register.FPCR.set v r) := by
  refine ⟨fun a ha => ?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have heq : a.holds (Register.FPCR.set v r) = a.holds r := by
    cases a <;> rfl
  rw [heq]; exact h.atoms a ha

private theorem kmc_fpsr (r : Regs) (v : BitVec 64) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg (Register.FPSR.set v r) := by
  refine ⟨fun a ha => ?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have heq : a.holds (Register.FPSR.set v r) = a.holds r := by
    cases a <;> rfl
  rw [heq]; exact h.atoms a ha

private theorem kmc_timer (k : Bank_BitVec_64) (hk : k ∈ w03TimerKeys) (r : Regs)
    (v : BitVec 64) (hK : KernelMaintainedCfg r) :
    KernelMaintainedCfg ((Regs.ref_BitVec_64 k).set v r) := by
  have hall : w03TimerKeys.all (fun k0 => kernelMaintainedCfgAtoms.all (fun x => match x with
      | .sys64 k' _ _ _ => k' != k0 | _ => true)) = true := by decide
  have hallk := List.all_eq_true.mp hall k hk
  refine ⟨fun a ha => ?_, ?_, ?_, ?_⟩
  · have heq : a.holds ((Regs.ref_BitVec_64 k).set v r) = a.holds r := by
      cases a with
      | sys64 k' lo w bv =>
        have hm := List.all_eq_true.mp hallk _ ha
        simp only [bne_iff_ne] at hm
        simp [Atom.holds, Regs.ref_BitVec_64, RegMap.set, hm]
      | _ => rfl
    rw [heq]; exact hK.atoms a ha
  · cases r; exact hK.edscrNonDebug
  · have hne : k ≠ .SCR_EL3 ∧ k ≠ .HCR_EL2 ∧ k ≠ .MAIR_EL1 ∧ k ≠ .MAIR_EL2 := by
      have h1 : w03TimerKeys.all (fun k0 =>
          k0 != .SCR_EL3 && k0 != .HCR_EL2 && k0 != .MAIR_EL1 && k0 != .MAIR_EL2) = true := by
        decide
      have h2 := List.all_eq_true.mp h1 k hk
      simp_all
    exact hK.mair.congr rfl (by simp [Regs.ref_BitVec_64, RegMap.set, Ne.symm hne.1])
      (by simp [Regs.ref_BitVec_64, RegMap.set, Ne.symm hne.2.1]) rfl
      (by simp [Regs.ref_BitVec_64, RegMap.set, Ne.symm hne.2.2.1])
      (by simp [Regs.ref_BitVec_64, RegMap.set, Ne.symm hne.2.2.2])
  · have hne : k ≠ .SCR_EL3 ∧ k ≠ .HCR_EL2 ∧ k ≠ .TCR_EL1 ∧ k ≠ .TCR_EL2 := by
      have h1 : w03TimerKeys.all (fun k0 =>
          k0 != .SCR_EL3 && k0 != .HCR_EL2 && k0 != .TCR_EL1 && k0 != .TCR_EL2) = true := by
        decide
      have h2 := List.all_eq_true.mp h1 k hk
      simp_all
    simpa [EL0E0pd1, Regs.ref_BitVec_64, RegMap.set,
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2,
      Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2.1, Ne.symm hne.2.2.2] using hK.e0pd1

private theorem ef_timer (k : Bank_BitVec_64) (hk : k ∈ w03TimerKeys) (r : Regs)
    (v : BitVec 64) (hE : ExecFrame r) :
    ExecFrame ((Regs.ref_BitVec_64 k).set v r) := by
  simp only [w03TimerKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hE

theorem execW_of_w03RegDelta {W : Footprint} {sX s u : State}
    (hs : ExecInvW W sX s) (hd : W03RegDelta s.regs u.regs)
    (hm : u.mem = s.mem) (ht : u.tags = s.tags) :
    ExecW sX u := by
  have hs' : ExecInvW W sX { u with regs := s.regs } :=
    sI_same s { u with regs := s.regs } rfl hm ht hs
  have hW : ExecW sX { u with regs := s.regs } := execW_of_execInvW hs'
  have hEq : ∀ r', u.regs = r' → { ({ u with regs := s.regs }) with regs := r' } = u := by
    intro r' hr'; cases u; simp only at hr'; subst hr'; rfl
  generalize hr : u.regs = r' at hd
  rw [← hEq r' hr]
  cases hd with
  | same => exact hW
  | nzcv n z c v =>
    exact execW_of_frame_w [.nzcv] _ (frames_nzcv n z c v)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact nzcv_disj_rd l hl)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact nzcv_disj_tr l hl)
      (fun h => h) (fun h => h) (kmc_nzcv _ n z c v) rfl hW
  | daif d a i f =>
    exact execW_of_frame_w _ _ (frames_daif d a i f) daif_disj_rd daif_disj_tr
      (fun h => h) (fun h => h) (kmc_daif _ d a i f) rfl hW
  | fpcr v =>
    exact execW_of_frame_w [.field .FPCR] _ (frames_fpcr v)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact fpcr_disj_rd l hl)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact fpcr_disj_tr l hl)
      (fun h => h) (fun h => h) (kmc_fpcr _ v) rfl hW
  | fpsr v =>
    exact execW_of_frame_w [.field .FPSR] _ (frames_fpsr v)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact fpsr_disj_rd l hl)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact fpsr_disj_tr l hl)
      (fun h => h) (fun h => h) (kmc_fpsr _ v) rfl hW
  | timer k hk v =>
    exact execW_of_frame_w [.bBitVec_64 k] _ (frames_b64_w k v)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact timer_disj_rd k hk l hl)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact timer_disj_tr k hk l hl)
      (fun h => h) (ef_timer k hk _ v) (kmc_timer k hk _ v) rfl hW

theorem gt_of_writeOutcome {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) {m : SailM Unit}
    (hm : ∀ s, ExecInvW W sX s → SysRegWriteOutcome s (m s)) :
    GT W sX E m := by
  intro s hs
  rcases hm s hs with ⟨u, hrun, hr, hm', ht⟩ | ⟨u, target, ec, htarget, hec, hrun, hr, hm', ht⟩ |
      ⟨u, hrun, hd, hm', ht⟩
  · rw [hrun]
    refine ⟨by decide, ?_⟩
    simp only [IsExceptionTaken]
    exact execW_of_execInvW (sI_same s u hr hm' ht hs)
  · rw [hrun]
    have hu : ExecInvW W sX u := sI_same s u hr hm' ht hs
    have hec' : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by
      rcases hec with rfl | rfl | rfl | rfl <;> decide
    rcases htarget with rfl | ⟨rfl, he2⟩ | rfl
    · exact g_trap1 ctx ec hec' u hu
    · have he2X : SimdAccess.el2At sX.regs = true := by
        rw [← el2At_of_execInvW hs]; exact he2
      exact g_trap2 ctx he2X ec hec' u hu
    · exact g_trap3 ctx ec hec' u hu
  · rw [hrun]
    exact execW_of_w03RegDelta hs hd hm' ht

end IsaWitness.ModelIface.Step.SysReg
