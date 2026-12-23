/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic
public meta import Lean
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.Base.Export.HostRegime

@[expose] public noncomputable section
open Lean Elab Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

private theorem isHighestEL_el0_run (s : IsaWitness.Std.State) :
    IsHighestEL EL0 s = .ok false s := by
  have hhi : HighestEL () s =
      .ok (if haveEL s.regs EL3 then EL3 else if haveEL s.regs EL2 then EL2 else EL1) s := by
    unfold HighestEL
    rw [Regime.bind_okS (Regime.haveEL_run EL3 s)]
    cases haveEL s.regs EL3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Regime.bind_okS (Regime.haveEL_run EL2 s)]
      cases haveEL s.regs EL2 <;> rfl
    · rfl
  unfold IsHighestEL
  rw [Regime.bind_okS hhi]
  cases haveEL s.regs EL3 <;> cases haveEL s.regs EL2 <;> rfl

theorem g_bind_amu_write_cond {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {α : Type} (msg : String) (k : Bool → SailM α)
    (hk : GT W sX E (k false)) :
    GT W sX E ((do
      if (← do let w1 ← readReg Register.PSTATE; IsHighestEL w1.EL) then
        (do let w3 ← __IMPDEF_boolean msg; pure ((!w3) : Bool))
      else pure false) >>= k) := by
  intro s hs
  have hel0 : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have hinner :
      (do
        if (← do let w1 ← readReg Register.PSTATE; IsHighestEL w1.EL) then
          (do let w3 ← __IMPDEF_boolean msg; pure ((!w3) : Bool))
        else pure false) s = .ok false s := by
    have hr : (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
    rw [Regime.bind_okS hr, hel0, Regime.bind_okS (isHighestEL_el0_run s)]; rfl
  rw [Regime.bind_okS hinner]
  exact hk s hs

theorem g_impDefSysRegWrite {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (t : Int) :
    S3DcVa.G (ExecInvW W sX) (ExecW sX) (Weak W sX) E
      (AArch64_ImpDefSysRegWrite op0 op1 crn crm op2 t) := by
  unfold AArch64_ImpDefSysRegWrite
  exact g_throw_undef

theorem g_throw_undef_G {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {α : Type} :
    S3DcVa.G (ExecInvW W sX) (ExecW sX) (Weak W sX) E
      (sailThrow (exception.Error_Undefined ()) : SailM α) :=
  g_throw_undef

/-! ## Halted-false short-circuit guards (SPM/PMU/SysReg EL3 SDD checks) -/

private theorem halted_false_of_inv {W : Footprint} {sX s : IsaWitness.Std.State}
    (hs : ExecInvW W sX s) : Halted () s = .ok false s := by
  rw [IsaWitness.Std.halted_run s, IsaWitness.Std.UserView.haltedAt_of_off hs.1.1.1.1.off]

theorem g_bind_halted_false_3 {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {α : Type}
    (a1 a2 a3 : SailM Bool) (c : Bool) (k : Bool → SailM α)
    (hk : GT W sX E (k false)) :
    GT W sX E ((do
      pure ((← do
        if (← do
          if (← do
            if (← Halted ()) then a1 else pure false)
          then a2 else pure false)
        then a3 else pure false) && c)) >>= k) := by
  intro s hs
  have hinner :
      (do
        pure ((← do
          if (← do
            if (← do
              if (← Halted ()) then a1 else pure false)
            then a2 else pure false)
          then a3 else pure false) && c) : SailM Bool) s = .ok false s := by
    rw [Regime.bind_okS (halted_false_of_inv hs)]
    rfl
  rw [Regime.bind_okS hinner]
  exact hk s hs

theorem g_bind_halted_false_4 {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {α : Type}
    (a1 a2 a3 a4 : SailM Bool) (k : Bool → SailM α)
    (hk : GT W sX E (k false)) :
    GT W sX E ((do
      if (← do
        if (← do
          if (← do
            if (← Halted ()) then a1 else pure false)
          then a2 else pure false)
        then a3 else pure false)
      then a4 else pure false) >>= k) := by
  intro s hs
  have hinner :
      (do
        if (← do
          if (← do
            if (← do
              if (← Halted ()) then a1 else pure false)
            then a2 else pure false)
          then a3 else pure false)
        then a4 else pure false : SailM Bool) s = .ok false s := by
    rw [Regime.bind_okS (halted_false_of_inv hs)]
    rfl
  rw [Regime.bind_okS hinner]
  exact hk s hs

theorem g_bind_halted_false_and2 {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {α : Type}
    (a1 a2 : SailM Bool) (c1 c2 : Bool) (k : Bool → SailM α)
    (hk : GT W sX E (k false)) :
    GT W sX E ((do
      pure ((← do
        if (← do
          pure ((← do
            if (← Halted ()) then a1 else pure false) && c1))
        then a2 else pure false) && c2)) >>= k) := by
  intro s hs
  have hinner :
      (do
        pure ((← do
          if (← do
            pure ((← do
              if (← Halted ()) then a1 else pure false) && c1))
          then a2 else pure false) && c2) : SailM Bool) s = .ok false s := by
    rw [Regime.bind_okS (halted_false_of_inv hs)]
    rfl
  rw [Regime.bind_okS hinner]
  exact hk s hs

/-! ## EL0 writable `PSTATE.{DIT,SSBS,TCO}` and `Bank_BitVec_64` (`TPIDR*`, `SCXTNUM`) -/

private theorem execW_of_frame {sX s : IsaWitness.Std.State} (L : List Loc) (f : Regs → Regs)
    (hFr : Footprint.Frames L f)
    (hRd : ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ L, LocAlg.overlap l l' = false)
    (hTr : ∀ l ∈ ArchFacts.translationControlLocs, ∀ l' ∈ L, LocAlg.overlap l l' = false)
    (hBtt : BttNotReset s.regs → BttNotReset (f s.regs))
    (hEF : ExecFrame s.regs → ExecFrame (f s.regs))
    (hKmc : KernelMaintainedCfg s.regs → KernelMaintainedCfg (f s.regs))
    (hIT : Register.ShouldAdvanceIT.get (f s.regs) = Register.ShouldAdvanceIT.get s.regs)
    (hW : ExecW sX s) :
    ExecW sX { s with regs := f s.regs } := by
  obtain ⟨hCER, hEF0, hKmc0, hIT0, hCfg, hTI⟩ := hW
  have hCER' : CycleExecReady { s with regs := f s.regs } :=
    hES.cycleExecReady_frames_value L f hFr s hRd (hBtt hCER.1.btt) hCER
  have hCfg' : ∀ va, Translate.cfgAt { s with regs := f s.regs } va = Translate.cfgAt sX va :=
    fun va => by
      have hag : Agree ArchFacts.translationControlLocs s.regs (f s.regs) :=
        hES.agree_of_disjoint hFr hTr s.regs
      exact (ArchFacts.cfgAtControlLocal s _ va hag).trans (hCfg va)
  exact ⟨hCER', hEF hEF0, hKmc hKmc0, hIT.trans hIT0, hCfg', hTI⟩

private theorem pstate_field_disj_rd (pf : PField)
    (h : pf = .DIT ∨ pf = .SSBS ∨ pf = .TCO) :
    ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs, LocAlg.overlap l (.pstate pf) = false := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem pstate_field_disj_tr (pf : PField)
    (h : pf = .DIT ∨ pf = .SSBS ∨ pf = .TCO) :
    ∀ l ∈ ArchFacts.translationControlLocs, LocAlg.overlap l (.pstate pf) = false := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem frames_pstate_dit (v : BitVec 1) :
    Footprint.Frames [.pstate .DIT] (fun r => { r with PSTATE := { r.PSTATE with DIT := v } }) := by
  intro r; cases r with | mk _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem frames_pstate_ssbs (v : BitVec 1) :
    Footprint.Frames [.pstate .SSBS]
      (fun r => { r with PSTATE := { r.PSTATE with SSBS := v } }) := by
  intro r; cases r with | mk _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem frames_pstate_tco (v : BitVec 1) :
    Footprint.Frames [.pstate .TCO] (fun r => { r with PSTATE := { r.PSTATE with TCO := v } }) := by
  intro r; cases r with | mk _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem kmc_pstate_dit (r : Regs) (v : BitVec 1) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg { r with PSTATE := { r.PSTATE with DIT := v } } := by
  refine ⟨fun a ha => ?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have hall : kernelMaintainedCfgAtoms.all (fun x => match x with
      | .pstate pf _ => pf != .DIT | _ => true) = true := by decide
  have heq : a.holds { r with PSTATE := { r.PSTATE with DIT := v } } = a.holds r := by
    cases a with
    | pstate pf bv =>
      have hm := List.all_eq_true.mp hall _ ha
      simp only [bne_iff_ne] at hm
      cases pf <;> first | exact (hm rfl).elim | rfl
    | _ => rfl
  rw [heq]; exact h.atoms a ha

private theorem kmc_pstate_ssbs (r : Regs) (v : BitVec 1) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg { r with PSTATE := { r.PSTATE with SSBS := v } } := by
  refine ⟨fun a ha => ?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have hall : kernelMaintainedCfgAtoms.all (fun x => match x with
      | .pstate pf _ => pf != .SSBS | _ => true) = true := by decide
  have heq : a.holds { r with PSTATE := { r.PSTATE with SSBS := v } } = a.holds r := by
    cases a with
    | pstate pf bv =>
      have hm := List.all_eq_true.mp hall _ ha
      simp only [bne_iff_ne] at hm
      cases pf <;> first | exact (hm rfl).elim | rfl
    | _ => rfl
  rw [heq]; exact h.atoms a ha

private theorem kmc_pstate_tco (r : Regs) (v : BitVec 1) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg { r with PSTATE := { r.PSTATE with TCO := v } } := by
  refine ⟨fun a ha => ?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have hall : kernelMaintainedCfgAtoms.all (fun x => match x with
      | .pstate pf _ => pf != .TCO | _ => true) = true := by decide
  have heq : a.holds { r with PSTATE := { r.PSTATE with TCO := v } } = a.holds r := by
    cases a with
    | pstate pf bv =>
      have hm := List.all_eq_true.mp hall _ ha
      simp only [bne_iff_ne] at hm
      cases pf <;> first | exact (hm rfl).elim | rfl
    | _ => rfl
  rw [heq]; exact h.atoms a ha

theorem g_write_pstate_dit {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    S3DcVa.G (ExecInvW W sX) (ExecW sX) (Weak W sX) E (do
      let w1 ← readReg Register.PSTATE
      let w2 ← X_read t 64
      writeReg Register.PSTATE
        { w1 with DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access w2 24]) }) := by
  intro s hs
  have hr : (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
  obtain ⟨v, t1, hx, hrx, hmx, htx⟩ := ps_xRead64 (W := W) (sX := sX) t ht s hs
  have hrun :
      ((do
        let w1 ← readReg Register.PSTATE
        let w2 ← X_read t 64
        writeReg Register.PSTATE
          { w1 with DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access w2 24]) }) :
        SailM Unit) s =
      .ok () { t1 with regs := { t1.regs with PSTATE :=
        { t1.regs.PSTATE with
          DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access v 24]) } } } := by
    rw [Regime.bind_okS hr, Regime.bind_okS hx, ← hrx]; rfl
  rw [hrun]
  have ht1I : ExecInvW W sX t1 := sI_same s t1 hrx hmx htx hs
  exact execW_of_frame [.pstate .DIT] _ (frames_pstate_dit _)
    (fun l hl l' hl' => by
      cases List.mem_singleton.1 hl'
      exact pstate_field_disj_rd .DIT (Or.inl rfl) l hl)
    (fun l hl l' hl' => by
      cases List.mem_singleton.1 hl'
      exact pstate_field_disj_tr .DIT (Or.inl rfl) l hl)
    (fun h => h) (fun h => h) (kmc_pstate_dit _ _) rfl (execW_of_execInvW ht1I)

theorem g_write_pstate_ssbs {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    S3DcVa.G (ExecInvW W sX) (ExecW sX) (Weak W sX) E (do
      let w1 ← readReg Register.PSTATE
      let w2 ← X_read t 64
      writeReg Register.PSTATE
        { w1 with SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access w2 12]) }) := by
  intro s hs
  have hr : (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
  obtain ⟨v, t1, hx, hrx, hmx, htx⟩ := ps_xRead64 (W := W) (sX := sX) t ht s hs
  have hrun :
      ((do
        let w1 ← readReg Register.PSTATE
        let w2 ← X_read t 64
        writeReg Register.PSTATE
          { w1 with SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access w2 12]) }) :
        SailM Unit) s =
      .ok () { t1 with regs := { t1.regs with PSTATE :=
        { t1.regs.PSTATE with
          SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access v 12]) } } } := by
    rw [Regime.bind_okS hr, Regime.bind_okS hx, ← hrx]; rfl
  rw [hrun]
  have ht1I : ExecInvW W sX t1 := sI_same s t1 hrx hmx htx hs
  exact execW_of_frame [.pstate .SSBS] _ (frames_pstate_ssbs _)
    (fun l hl l' hl' => by
      cases List.mem_singleton.1 hl'
      exact pstate_field_disj_rd .SSBS (Or.inr (Or.inl rfl)) l hl)
    (fun l hl l' hl' => by
      cases List.mem_singleton.1 hl'
      exact pstate_field_disj_tr .SSBS (Or.inr (Or.inl rfl)) l hl)
    (fun h => h) (fun h => h) (kmc_pstate_ssbs _ _) rfl (execW_of_execInvW ht1I)

theorem g_write_pstate_tco {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    S3DcVa.G (ExecInvW W sX) (ExecW sX) (Weak W sX) E (do
      let w1 ← readReg Register.PSTATE
      let w2 ← X_read t 64
      writeReg Register.PSTATE
        { w1 with TCO := BitVec.setWidth 1 (BitVec.join1 [BitVec.access w2 25]) }) := by
  intro s hs
  have hr : (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
  obtain ⟨v, t1, hx, hrx, hmx, htx⟩ := ps_xRead64 (W := W) (sX := sX) t ht s hs
  have hrun :
      ((do
        let w1 ← readReg Register.PSTATE
        let w2 ← X_read t 64
        writeReg Register.PSTATE
          { w1 with TCO := BitVec.setWidth 1 (BitVec.join1 [BitVec.access w2 25]) }) :
        SailM Unit) s =
      .ok () { t1 with regs := { t1.regs with PSTATE :=
        { t1.regs.PSTATE with
          TCO := BitVec.setWidth 1 (BitVec.join1 [BitVec.access v 25]) } } } := by
    rw [Regime.bind_okS hr, Regime.bind_okS hx, ← hrx]; rfl
  rw [hrun]
  have ht1I : ExecInvW W sX t1 := sI_same s t1 hrx hmx htx hs
  exact execW_of_frame [.pstate .TCO] _ (frames_pstate_tco _)
    (fun l hl l' hl' => by
      cases List.mem_singleton.1 hl'
      exact pstate_field_disj_rd .TCO (Or.inr (Or.inr rfl)) l hl)
    (fun l hl l' hl' => by
      cases List.mem_singleton.1 hl'
      exact pstate_field_disj_tr .TCO (Or.inr (Or.inr rfl)) l hl)
    (fun h => h) (fun h => h) (kmc_pstate_tco _ _) rfl (execW_of_execInvW ht1I)

private theorem b64_disj_rd (k : Bank_BitVec_64)
    (h : k = .TPIDR_EL0 ∨ k = .TPIDR2_EL0 ∨ k = .SCXTNUM_EL0) :
    ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs, LocAlg.overlap l (.bBitVec_64 k) = false := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem b64_disj_tr (k : Bank_BitVec_64)
    (h : k = .TPIDR_EL0 ∨ k = .TPIDR2_EL0 ∨ k = .SCXTNUM_EL0) :
    ∀ l ∈ ArchFacts.translationControlLocs, LocAlg.overlap l (.bBitVec_64 k) = false := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem frames_ref_b64 (k : Bank_BitVec_64) (v : BitVec 64) :
    Footprint.Frames [.bBitVec_64 k] (fun r => (Regs.ref_BitVec_64 k).set v r) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy, Regs.ref_BitVec_64]
  congr 1; funext j
  by_cases h : j = k <;> simp [RegMap.set, h]

private theorem kmc_set_b64 (k : Bank_BitVec_64)
    (h : k = .TPIDR_EL0 ∨ k = .TPIDR2_EL0 ∨ k = .SCXTNUM_EL0) (r : Regs) (v : BitVec 64)
    (hK : KernelMaintainedCfg r) :
    KernelMaintainedCfg ((Regs.ref_BitVec_64 k).set v r) := by
  have hall : kernelMaintainedCfgAtoms.all (fun x => match x with
      | .sys64 k' _ _ _ => k' != k | _ => true) = true := by
    rcases h with rfl | rfl | rfl <;> decide
  refine ⟨fun a ha => ?_, ?_, ?_, ?_⟩
  · have heq : a.holds ((Regs.ref_BitVec_64 k).set v r) = a.holds r := by
      cases a with
      | sys64 k' lo w bv =>
        have hm := List.all_eq_true.mp hall _ ha
        simp only [bne_iff_ne] at hm
        simp [Atom.holds, Regs.ref_BitVec_64, RegMap.set, hm]
      | _ => rfl
    rw [heq]; exact hK.atoms a ha
  · cases r; exact hK.edscrNonDebug
  · rcases h with rfl | rfl | rfl <;>
      exact hK.mair.congr rfl (by simp [Regs.ref_BitVec_64, RegMap.set])
        (by simp [Regs.ref_BitVec_64, RegMap.set]) rfl (by simp [Regs.ref_BitVec_64, RegMap.set])
        (by simp [Regs.ref_BitVec_64, RegMap.set])
  · rcases h with rfl | rfl | rfl <;>
      simpa [EL0E0pd1, Regs.ref_BitVec_64, RegMap.set] using hK.e0pd1

private theorem ef_set_b64 (k : Bank_BitVec_64)
    (h : k = .TPIDR_EL0 ∨ k = .TPIDR2_EL0 ∨ k = .SCXTNUM_EL0) (r : Regs) (v : BitVec 64)
    (hE : ExecFrame r) :
    ExecFrame ((Regs.ref_BitVec_64 k).set v r) := by
  rcases h with rfl | rfl | rfl <;> exact hE

theorem g_write_el0_b64 {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} (k : Bank_BitVec_64)
    (hk : k = .TPIDR_EL0 ∨ k = .TPIDR2_EL0 ∨ k = .SCXTNUM_EL0) (v : BitVec 64) :
    S3DcVa.G (ExecInvW W sX) (ExecW sX) (Weak W sX) E (writeReg (Regs.ref_BitVec_64 k) v) :=
  fun s hs =>
    execW_of_frame [.bBitVec_64 k] _ (frames_ref_b64 k v)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact b64_disj_rd k hk l hl)
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact b64_disj_tr k hk l hl)
      (fun h => h) (ef_set_b64 k hk s.regs v) (kmc_set_b64 k hk s.regs v) rfl
      (execW_of_execInvW hs)

/-! ## Extra write-handler pruning lemmas (RMR_EL3, DBGDTR_EL0, PMU, POR_EL0) -/

theorem g_bind_pstate_el_eq_el3_false {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {β : Type}
    (k : Bool → SailM β) (hk : GT W sX E (k false)) :
    GT W sX E
      ((do
        if ((← do
              let w0 ← ((do readReg Register.PSTATE) : SailM ProcState)
              pure ((w0.EL == EL3) : Bool)) : Bool)
        then IsHighestEL EL3
        else pure false) >>= k) := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have hrun :
      ((do
        if ((← do
              let w0 ← ((do readReg Register.PSTATE) : SailM ProcState)
              pure ((w0.EL == EL3) : Bool)) : Bool)
        then IsHighestEL EL3
        else pure false) >>= k) s = k false s := by
    simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure,
      show Register.PSTATE.get s.regs = s.regs.PSTATE from rfl, hel,
      show (EL0 == EL3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [hrun]
  exact hk s hs

theorem g_bind_readMDSCR_tdcc {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {β : Type}
    (ctx : SysRegCtx W sX E)
    (htdcc : ∀ u, ExecInvW W sX u →
      _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get u.regs) = 1#1)
    (k : BitVec 64 → SailM β)
    (hk : ∀ v : BitVec 64,
      _get_MDSCR_EL1_Type_EnSPM v = 0#1 →
      _get_MDSCR_EL1_Type_TDCC v = 1#1 → GT W sX E (k v)) :
    GT W sX E (readReg Register.MDSCR_EL1 >>= k) := by
  intro s hs
  exact hk (Register.MDSCR_EL1.get s.regs) (ctx.spmOff s hs) (htdcc s hs) s hs

theorem g_bind_pmu_en_uen_true {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {β : Type}
    (ctx : SysRegCtx W sX E) {en : BitVec 1} (hen : en = 0#1) (k : Bool → SailM β)
    (hk : GT W sX E (k true)) :
    GT W sX E
      ((do
        if ((← do
              if ((← do IsFeatureImplemented .FEAT_PMUv3p9) : Bool) then
                (do
                  let w1 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  let w2 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  pure ((((_get_PMUSERENR_EL0_Type_UEN w1) +++
                    (_get_PMUSERENR_EL0_Type_EN w2)) == 0b00#2) : Bool))
              else pure false) : Bool)
        then pure true
        else
          (do
            pure ((← do
              let w3 ← ((do IsFeatureImplemented .FEAT_PMUv3p9) : SailM Bool)
              pure ((! w3) : Bool)) && ((en == 0#1) : Bool)))) >>= k) := by
  intro s hs
  obtain ⟨hEN, _, _, hUEN⟩ := ctx.perfOff s hs
  have hf := feature_run .FEAT_PMUv3p9 s
  have hrun :
      ((do
        if ((← do
              if ((← do IsFeatureImplemented .FEAT_PMUv3p9) : Bool) then
                (do
                  let w1 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  let w2 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  pure ((((_get_PMUSERENR_EL0_Type_UEN w1) +++
                    (_get_PMUSERENR_EL0_Type_EN w2)) == 0b00#2) : Bool))
              else pure false) : Bool)
        then pure true
        else
          (do
            pure ((← do
              let w3 ← ((do IsFeatureImplemented .FEAT_PMUv3p9) : SailM Bool)
              pure ((! w3) : Bool)) && ((en == 0#1) : Bool)))) >>= k) s = k true s := by
    cases hfb : featureAt s.regs .FEAT_PMUv3p9
    · rw [hfb] at hf
      simp only [Bind.bind, EStateM.bind, hf, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure,
        Bool.not_false, hen, beq_self_eq_true, Bool.and_self]
    · rw [hfb] at hf
      simp only [Bind.bind, EStateM.bind, hf, ↓reduceIte, PreSail.readReg_apply, hUEN, hEN,
        pure, EStateM.pure]
      rfl
  rw [hrun]
  exact hk s hs

theorem g_bind_pmu_en_uen_ne01_true {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {β : Type}
    (ctx : SysRegCtx W sX E) {en : BitVec 1} (hen : en = 0#1) (k : Bool → SailM β)
    (hk : GT W sX E (k true)) :
    GT W sX E
      ((do
        if ((← do
              if ((← do IsFeatureImplemented .FEAT_PMUv3p9) : Bool) then
                (do
                  let w1 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  let w2 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  pure ((((_get_PMUSERENR_EL0_Type_UEN w1) +++
                    (_get_PMUSERENR_EL0_Type_EN w2)) != 0b01#2) : Bool))
              else pure false) : Bool)
        then pure true
        else
          (do
            pure ((← do
              let w3 ← ((do IsFeatureImplemented .FEAT_PMUv3p9) : SailM Bool)
              pure ((! w3) : Bool)) && ((en == 0#1) : Bool)))) >>= k) := by
  intro s hs
  obtain ⟨hEN, _, _, hUEN⟩ := ctx.perfOff s hs
  have hf := feature_run .FEAT_PMUv3p9 s
  have hrun :
      ((do
        if ((← do
              if ((← do IsFeatureImplemented .FEAT_PMUv3p9) : Bool) then
                (do
                  let w1 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  let w2 ← ((do readReg Register.PMUSERENR_EL0) : SailM (BitVec 64))
                  pure ((((_get_PMUSERENR_EL0_Type_UEN w1) +++
                    (_get_PMUSERENR_EL0_Type_EN w2)) != 0b01#2) : Bool))
              else pure false) : Bool)
        then pure true
        else
          (do
            pure ((← do
              let w3 ← ((do IsFeatureImplemented .FEAT_PMUv3p9) : SailM Bool)
              pure ((! w3) : Bool)) && ((en == 0#1) : Bool)))) >>= k) s = k true s := by
    cases hfb : featureAt s.regs .FEAT_PMUv3p9
    · rw [hfb] at hf
      simp only [Bind.bind, EStateM.bind, hf, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure,
        Bool.not_false, hen, beq_self_eq_true, Bool.and_self]
    · rw [hfb] at hf
      simp only [Bind.bind, EStateM.bind, hf, ↓reduceIte, PreSail.readReg_apply, hUEN, hEN,
        pure, EStateM.pure]
      rfl
  rw [hrun]
  exact hk s hs

theorem g_bind_readSCR_pien {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {β : Type}
    (hpien : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1)
    (k : BitVec 64 → SailM β)
    (hk : ∀ v : BitVec 64, _get_SCR_EL3_Type_PIEn v = 0#1 → GT W sX E (k v)) :
    GT W sX E (readReg Register.SCR_EL3 >>= k) := by
  intro s hs
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hs.1.2 (.bBitVec_64 .SCR_EL3) (by unfold Exception.Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  have hEq : Register.SCR_EL3.get s.regs = Register.SCR_EL3.get sX.regs := by
    simp only [Register.SCR_EL3, Regs.ref_BitVec_64, hS]
  exact hk (Register.SCR_EL3.get s.regs) (hEq ▸ hpien) s hs

theorem g_bind_haveEL3_and_pien {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop} {β : Type}
    {pien : BitVec 1} (hp : pien = 0#1) (k : Bool → SailM β)
    (hk : GT W sX E (k true)) :
    GT W sX E ((do pure ((← do HaveEL EL3) && ((pien == 0#1) : Bool))) >>= k) := by
  intro s hs
  have hEL3 : HaveEL EL3 s = .ok true s := by
    rw [IsaWitness.Std.Regime.haveEL_run, hs.1.1.1.2.2.1]
  have hrun :
      ((do pure ((← do HaveEL EL3) && ((pien == 0#1) : Bool))) >>= k) s = k true s := by
    change EStateM.bind (EStateM.bind (HaveEL EL3) _) k s = _
    simp only [EStateM.bind, hEL3, hp, beq_self_eq_true, Bool.and_self, pure, EStateM.pure]
  rw [hrun]
  exact hk s hs

/-! ## MetaM write-handler `GT` solver -/

section MetaWriteSolver
open Lean Elab Command Tactic Meta

/-- Does `e` syntactically mention `ArmFull.Functions.EL2Enabled`? -/
private meta def hasEL2 (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf ``ArmFull.Functions.EL2Enabled).isSome

/-- Strip metadata, `let`, and `mdata` without unfolding definitions. -/
private meta partial def stripMeta (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => stripMeta b
  | .letE _ _ v b _ => stripMeta (b.instantiate1 v)
  | _ => pure e

/-- Extract the action `m` from `GT/G ... m`, `Ps ... m`, or `PsEL2 ... m`. -/
private meta def getAction (gty : Expr) : MetaM Expr := do
  let gty ← instantiateMVars gty
  stripMeta gty.appArg!

/-- Run a tactic syntax on the current main goal, returning `true` iff it closes it. -/
private meta def tryClose (stx : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    evalTactic stx
    if (← getGoals).isEmpty then return true
    saved.restore; return false
  catch _ =>
    saved.restore; return false

/-- Linear O(N) prover for `Ps W sX m`. -/
private meta partial def solvePs : TacticM Unit := do
  let g ← getMainGoal
  let m ← g.withContext do getAction (← g.getType)
  if m.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| with_reducible exact ps_pure _))
  else if m.isAppOf ``readReg then
    evalTactic (← `(tactic| with_reducible exact ps_readReg _))
  else if m.isAppOf ``ArmFull.Functions.IsFeatureImplemented then
    evalTactic (← `(tactic| with_reducible exact ps_isFeatureImplemented _))
  else if m.isAppOf ``ArmFull.Functions.HaveEL then
    evalTactic (← `(tactic| with_reducible exact ps_haveEL _))
  else if m.isAppOf ``ArmFull.Functions.EL2Enabled then
    evalTactic (← `(tactic| with_reducible exact ps_el2Enabled))
  else if m.isAppOf ``ArmFull.Functions.EDSCR_read then
    evalTactic (← `(tactic| with_reducible exact ps_edscr_read))
  else if m.isAppOf ``ArmFull.Functions.Halted then
    evalTactic (← `(tactic| with_reducible exact ps_halted))
  else if m.isAppOf ``ArmFull.Functions.PhysicalCountInt then
    evalTactic (← `(tactic| with_reducible exact ps_physicalCountInt))
  else if m.isAppOf ``ArmFull.Functions.IsHighestEL then
    evalTactic (← `(tactic| with_reducible exact ps_isHighestEL _))
  else if m.isAppOf ``ArmFull.occLabel then
    evalTactic (← `(tactic| with_reducible exact ps_occLabel _))
  else if m.isAppOf ``ArmFull.undefined_int_at then
    evalTactic (← `(tactic| with_reducible exact ps_undef_int _))
  else if m.isAppOf ``ArmFull.undefined_bool_at then
    evalTactic (← `(tactic| with_reducible exact ps_undef_bool _))
  else if m.isAppOf ``ArmFull.undefined_bitvector_at then
    evalTactic (← `(tactic| with_reducible exact ps_undef_bv _ _))
  else if m.isAppOf ``ArmFull.Functions.__IMPDEF_boolean then
    evalTactic (← `(tactic| with_reducible exact ps_impdef_el3_sdd))
  else if m.isAppOf ``ArmFull.Functions.__UNKNOWN_bits then
    evalTactic (← `(tactic| with_reducible exact ps_unknown_bits _))
  else if m.isAppOf ``ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field then
    evalTactic (← `(tactic| with_reducible exact ps_get_selected_SPMACCESSR_EL1_field))
  else if m.isAppOf ``ArmFull.Functions.__get_FPCR then
    evalTactic (← `(tactic| with_reducible exact ps_get_FPCR _))
  else if m.isAppOf ``ArmFull.Functions.AArch64_GetNumEventCountersAccessible then
    evalTactic (← `(tactic| with_reducible exact ps_getNumEventCountersAccessible))
  else if m.isAppOf ``ArmFull.Functions.X_read then
    evalTactic (← `(tactic| (with_reducible refine ps_xRead64 _ ?_); assumption))
  else if m.isAppOf ``ArmFull.Functions.IsG1ActivityMonitorImplemented then
    evalTactic (← `(tactic| (with_reducible refine ps_isG1ActivityMonitorImplemented _ ?_); omega))
  else if m.isAppOf ``Bind.bind then
    evalTactic (← `(tactic| with_reducible refine ps_bind ?_ fun _ => ?_))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; solvePs
      setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solvePs
    | _ => throwError "solvePs: unexpected goals after ps_bind"
  else if m.isAppOf ``ite then
    evalTactic (← `(tactic| with_reducible refine ps_ite _ (fun _ => ?_) (fun _ => ?_)))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; solvePs
      setGoals [g2]; solvePs
    | _ => throwError "solvePs: unexpected goals after ps_ite"
  else
    throwError m!"solvePs: unhandled action {m}"

/-- Linear O(N) prover for `PsEL2 W sX m` (only used when `hasEL2 m`!). -/
private meta partial def solvePsEL2 : TacticM Unit := do
  let g ← getMainGoal
  let m ← g.withContext do getAction (← g.getType)
  if m.isAppOf ``ArmFull.Functions.EL2Enabled then
    evalTactic (← `(tactic| with_reducible exact psEL2_el2Enabled))
  else if m.isAppOf ``Pure.pure then
    let val ← stripMeta m.appArg!
    if val.isConstOf ``Bool.false then
      evalTactic (← `(tactic| with_reducible exact psEL2_pure_false))
    else
      evalTactic (← `(tactic| with_reducible refine psEL2_pure_of ?_))
      evalTactic (← `(tactic| intro h_el2))
      evalTactic (← `(tactic|
        try (simp only [Bool.and_eq_true, Bool.false_and, Bool.and_false] at h_el2)))
      evalTactic (← `(tactic| all_goals (try contradiction)))
      evalTactic (← `(tactic| all_goals (try (cases h_el2))))
      evalTactic (← `(tactic| all_goals sysreg_proj_el2))
  else if m.isAppOf ``Bind.bind then
    let a ← stripMeta m.appFn!.appArg!
    if a.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| with_reducible refine psEL2_bind_pure ?_))
      evalTactic (← `(tactic| try dsimp only)); solvePsEL2
    else if hasEL2 a then
      evalTactic (← `(tactic| with_reducible refine psEL2_bind_el2 ?_ fun _ _ => ?_))
      let gs ← getGoals
      match gs with
      | [g1, g2] =>
        setGoals [g1]; solvePsEL2
        setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solvePsEL2
      | _ => throwError "solvePsEL2: unexpected goals after psEL2_bind_el2"
    else
      evalTactic (← `(tactic| with_reducible refine psEL2_bind_ps ?_ fun _ => ?_))
      let gs ← getGoals
      match gs with
      | [g1, g2] =>
        setGoals [g1]; solvePs
        setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solvePsEL2
      | _ => throwError "solvePsEL2: unexpected goals after psEL2_bind_ps"
  else if m.isAppOf ``ite then
    evalTactic (← `(tactic| with_reducible refine psEL2_ite _ (fun _ => ?_) (fun _ => ?_)))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; solvePsEL2
      setGoals [g2]; solvePsEL2
    | _ => throwError "solvePsEL2: unexpected goals after psEL2_ite"
  else
    -- If el2At sX.regs = true is already in scope, any Ps Bool is PsEL2.
    evalTactic (← `(tactic| with_reducible refine psEL2_of_el2 ?_ ?_))
    let [g1, g2] ← getGoals | throwError m!"solvePsEL2: unhandled action {m}"
    setGoals [g2]; evalTactic (← `(tactic| sysreg_proj_el2))
    if !(← getGoals).isEmpty then throwError m!"solvePsEL2: unhandled action {m}"
    setGoals [g1]; solvePs


private meta partial def hasHalted (e : Expr) : Bool :=
  if e.isConstOf ``ArmFull.Functions.Halted then true
  else match e with
    | .app f a => hasHalted f || hasHalted a
    | .lam _ _ b _ => hasHalted b
    | .letE _ _ v b _ => hasHalted v || hasHalted b
    | .mdata _ b => hasHalted b
    | _ => false

private meta partial def hasPMUSERENR (e : Expr) : Bool :=
  if e.isConstOf ``ArmFull.Register.PMUSERENR_EL0 then true
  else match e with
    | .app f a => hasPMUSERENR f || hasPMUSERENR a
    | .lam _ _ b _ => hasPMUSERENR b
    | .letE _ _ v b _ => hasPMUSERENR v || hasPMUSERENR b
    | .mdata _ b => hasPMUSERENR b
    | _ => false

/-- Syntactic MetaM `GT` solver for Write4..7 SysReg handlers (mirrors `solveGT` + write leaves). -/
private meta partial def solveWriteGT : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if !ty.isAppOf ``GT && !ty.isAppOf ``S3DcVa.G then
    throwError m!"solveWriteGT: expected GT goal, got {ty}"
  let m ← stripMeta ty.appArg!
  if m.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| exact g_pure_gt _))
  else if m.isAppOf ``sailThrow then
    evalTactic (← `(tactic| exact g_throw_undef_G))
  else if m.isAppOf ``ArmFull.Functions.AArch64_ImpDefSysRegWrite then
    evalTactic (← `(tactic| exact g_impDefSysRegWrite _ _ _ _ _ _))
  else if m.isAppOf ``writeReg then
    let reg ← stripMeta m.appFn!.appArg!
    if reg.isConstOf ``ArmFull.Register.PSTATE then
      let saved ← saveState
      let ok ← (try
        evalTactic (← `(tactic| first
          | exact g_write_pstate_dit _ (by assumption)
          | exact g_write_pstate_ssbs _ (by assumption)
          | exact g_write_pstate_tco _ (by assumption)))
        pure true
      catch _ => saved.restore; pure false)
      if !ok then throwError m!"solveWriteGT: unhandled PSTATE write {m}"
    else if reg.isConstOf ``ArmFull.Register.TPIDR_EL0 then
      evalTactic (← `(tactic| exact g_write_el0_b64 .TPIDR_EL0 (Or.inl rfl) _))
    else if reg.isConstOf ``ArmFull.Register.TPIDR2_EL0 then
      evalTactic (← `(tactic| exact g_write_el0_b64 .TPIDR2_EL0 (Or.inr (Or.inl rfl)) _))
    else if reg.isConstOf ``ArmFull.Register.SCXTNUM_EL0 then
      evalTactic (← `(tactic| exact g_write_el0_b64 .SCXTNUM_EL0 (Or.inr (Or.inr rfl)) _))
    else
      throwError m!"solveWriteGT: unhandled writeReg {reg}"
  else if m.isAppOf ``ArmFull.Functions.AArch64_SystemAccessTrap then
    let tgt ← stripMeta m.appFn!.appArg!
    if tgt.isConstOf ``ArmFull.Functions.EL1 then
      evalTactic (← `(tactic| (with_reducible refine g_trap1 ?_ _ ?_);
        (focus (assumption; done)); (focus (decide; done))))
    else if tgt.isConstOf ``ArmFull.Functions.EL2 then
      evalTactic (← `(tactic| (with_reducible refine g_trap2 ?_ ?_ _ ?_);
        (focus (assumption; done)); (focus (sysreg_proj_el2; done)); (focus (decide; done))))
    else if tgt.isConstOf ``ArmFull.Functions.EL3 then
      evalTactic (← `(tactic| (with_reducible refine g_trap3 ?_ _ ?_);
        (focus (assumption; done)); (focus (decide; done))))
    else
      throwError m!"solveWriteGT: unhandled trap target {tgt}"
  else if m.isAppOf ``ArmFull.Functions.X_set then
    evalTactic (← `(tactic| (with_reducible refine g_xSet64 _ ?_ _); assumption))
  else if m.isAppOf ``ite then
    let saved ← saveState
    let posOk ← (try
      evalTactic (← `(tactic| with_reducible refine g_ite_pos ?_ ?_))
      let [gc, gt] ← getGoals | throwError "ite_pos"
      setGoals [gc]
      evalTactic (← `(tactic| sysreg_proj_cond_true))
      if !(← getGoals).isEmpty then throwError "cond_true incomplete"
      setGoals [gt]
      pure true
    catch _ => saved.restore; pure false)
    if posOk then solveWriteGT; return
    let saved2 ← saveState
    let negOk ← (try
      evalTactic (← `(tactic| with_reducible refine g_ite_neg ?_ ?_))
      let [gc, gf] ← getGoals | throwError "ite_neg"
      setGoals [gc]
      evalTactic (← `(tactic| sysreg_proj_cond_false))
      if !(← getGoals).isEmpty then throwError "cond_false incomplete"
      setGoals [gf]
      pure true
    catch _ => saved2.restore; pure false)
    if negOk then solveWriteGT; return
    evalTactic (← `(tactic| with_reducible refine g_iteH (fun _ => ?_) (fun _ => ?_)))
    let [g1, g2] ← getGoals | throwError "solveWriteGT: unexpected goals after g_iteH"
    setGoals [g1]; solveWriteGT
    setGoals [g2]; solveWriteGT
  else if m.isAppOf ``Bind.bind then
    let a ← stripMeta m.appFn!.appArg!
    if a.isAppOf ``readReg then
      let reg ← stripMeta a.appArg!
      if reg.isConstOf ``ArmFull.Register.PSTATE then
        let saved ← saveState
        let wOk ← (try
          evalTactic (← `(tactic| first
            | exact g_write_pstate_dit _ (by assumption)
            | exact g_write_pstate_ssbs _ (by assumption)
            | exact g_write_pstate_tco _ (by assumption)))
          pure true
        catch _ => saved.restore; pure false)
        if wOk then return
        evalTactic (← `(tactic| with_reducible refine g_bind_readPSTATE _ fun _ _ => ?_))
        evalTactic (← `(tactic| try dsimp only)); solveWriteGT
      else if reg.isConstOf ``ArmFull.Register.MDSCR_EL1 then
        let saved ← saveState
        let tdccOk ← (try
          evalTactic (← `(tactic|
            (with_reducible refine g_bind_readMDSCR_tdcc ?_ ?_ _ fun _ _ _ => ?_);
            (focus (assumption; done)); (focus (assumption; done))))
          pure true
        catch _ => saved.restore; pure false)
        if !tdccOk then
          evalTactic (← `(tactic| (with_reducible refine g_bind_readMDSCR ?_ _ fun _ _ => ?_);
            (focus (assumption; done))))
        evalTactic (← `(tactic| try dsimp only)); solveWriteGT
      else if reg.isConstOf ``ArmFull.Register.SCR_EL3 then
        let saved ← saveState
        let pienOk ← (try
          evalTactic (← `(tactic|
            (with_reducible refine g_bind_readSCR_pien ?_ _ fun _ _ => ?_);
            (focus (assumption; done))))
          pure true
        catch _ => saved.restore; pure false)
        if !pienOk then
          evalTactic (← `(tactic| with_reducible refine g_bind_ps (ps_readReg _) fun _ => ?_))
        evalTactic (← `(tactic| try dsimp only)); solveWriteGT
      else if reg.isConstOf ``ArmFull.Register.PMUSERENR_EL0 then
        evalTactic (← `(tactic|
          (with_reducible refine g_bind_readPMUSERENR ?_ _ fun _ _ _ _ _ _ => ?_);
          (focus (assumption; done))))
        evalTactic (← `(tactic| try dsimp only)); solveWriteGT
      else
        evalTactic (← `(tactic| with_reducible refine g_bind_ps (ps_readReg _) fun _ => ?_))
        evalTactic (← `(tactic| try dsimp only)); solveWriteGT
    else if a.isAppOf ``ArmFull.Functions.Halted then
      evalTactic (← `(tactic| with_reducible refine g_bind_halted _ ?_))
      evalTactic (← `(tactic| try dsimp only)); solveWriteGT
    else if a.isAppOf ``ArmFull.Functions.IsHighestEL then
      let saved ← saveState
      let ok ← (try
        evalTactic (← `(tactic| with_reducible refine g_bind_isHighestEL_el0 _ ?_ _ ?_))
        let [g1, g2] ← getGoals | throwError "ih"
        setGoals [g1]; evalTactic (← `(tactic| assumption))
        if !(← getGoals).isEmpty then throwError "ih"
        setGoals [g2]; pure true
      catch _ => saved.restore; pure false)
      if ok then evalTactic (← `(tactic| try dsimp only)); solveWriteGT; return
      evalTactic (← `(tactic| with_reducible refine g_bind_ps (ps_isHighestEL _) fun _ => ?_))
      evalTactic (← `(tactic| try dsimp only)); solveWriteGT
    else if a.isAppOf ``ArmFull.Functions.EL2Enabled then
      evalTactic (← `(tactic| with_reducible refine g_bind_el2Enabled_gt _ fun _ _ => ?_))
      evalTactic (← `(tactic| try dsimp only)); solveWriteGT
    else if a.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| with_reducible refine g_bind_pure ?_))
      evalTactic (← `(tactic| try dsimp only)); solveWriteGT
    else
      let saved0 ← saveState
      let pruneOk ← (try
        if hasPMUSERENR a then
          evalTactic (← `(tactic| first
            | ((with_reducible refine g_bind_pmu_en_uen_true ?_ ?_ _ ?_);
               (focus (assumption; done)); (focus (assumption; done)))
            | ((with_reducible refine g_bind_pmu_en_uen_ne01_true ?_ ?_ _ ?_);
               (focus (assumption; done)); (focus (assumption; done)))))
          pure true
        else if hasHalted a then
          evalTactic (← `(tactic| first
            | with_reducible refine g_bind_halted_false_3 _ _ _ _ _ ?_
            | with_reducible refine g_bind_halted_false_4 _ _ _ _ _ ?_
            | with_reducible refine g_bind_halted_false_and2 _ _ _ _ _ ?_))
          pure true
        else
          evalTactic (← `(tactic| first
            | with_reducible refine g_bind_pstate_el_eq_el3_false _ ?_
            | ((with_reducible refine g_bind_haveEL3_and_pien ?_ _ ?_);
               (focus (assumption; done)))
            | with_reducible refine g_bind_amu_write_cond _ _ ?_))
          pure true
      catch _ => saved0.restore; pure false)
      if pruneOk then
        evalTactic (← `(tactic| try dsimp only)); solveWriteGT; return
      if hasEL2 a then
        let saved ← saveState
        let el2Ok ← (try
          evalTactic (← `(tactic| with_reducible refine g_bind_psEL2 ?_ fun _ _ => ?_))
          let [g1, g2] ← getGoals | throwError "psEL2"
          setGoals [g1]; solvePsEL2
          if !(← getGoals).isEmpty then throwError "psEL2 incomplete"
          setGoals [g2]
          pure true
        catch _ => saved.restore; pure false)
        if el2Ok then
          evalTactic (← `(tactic| try dsimp only)); solveWriteGT; return
        evalTactic (← `(tactic| with_reducible refine g_bind_ps ?_ fun _ => ?_))
        let [g1, g2] ← getGoals | throwError "ps_fb"
        setGoals [g1]; solvePs
        setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solveWriteGT
      else
        let saved ← saveState
        let psOk ← (try
          evalTactic (← `(tactic| with_reducible refine g_bind_ps ?_ fun _ => ?_))
          let [g1, g2] ← getGoals | throwError "ps"
          setGoals [g1]; solvePs
          if !(← getGoals).isEmpty then throwError "ps incomplete"
          setGoals [g2]
          pure true
        catch _ => saved.restore; pure false)
        if psOk then
          evalTactic (← `(tactic| try dsimp only)); solveWriteGT; return
        if a.isAppOf ``Bind.bind then
          evalTactic (← `(tactic| with_reducible refine g_bind_assoc ?_))
          evalTactic (← `(tactic| try dsimp only)); solveWriteGT
        else if a.isAppOf ``ite then
          evalTactic (← `(tactic| with_reducible refine g_bind_ite _ (fun _ => ?_) (fun _ => ?_)))
          let [g1, g2] ← getGoals | throwError "bind_ite"
          setGoals [g1]; solveWriteGT
          setGoals [g2]; solveWriteGT
        else
          throwError m!"solveWriteGT: unhandled bind LHS {a}"
  else
    throwError m!"solveWriteGT: unhandled action {m}"

elab "sysreg_proj_write_gt" : tactic => solveWriteGT

elab "#sysreg_proj_write_gt " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_gt"))
  elabCommand (← `(command|
    set_option maxRecDepth 4000 in
    set_option maxHeartbeats 400000 in
    theorem $name {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
        {E : IsaWitness.Std.State → Prop}
        (ctx : IsaWitness.ModelIface.Step.SysReg.Projected.SysRegCtx W sX E)
        (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
        (ht : 0 ≤ t ∧ t ≤ 31) :
        IsaWitness.ModelIface.Step.SysReg.Projected.GT W sX E
          ($handler el op0 op1 crn op2 crm t) := by
      unfold $handler
      sysreg_proj_write_gt))

end MetaWriteSolver

end IsaWitness.ModelIface.Step.SysReg.Projected
