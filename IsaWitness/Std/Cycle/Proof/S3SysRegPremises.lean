/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapEntry

/-!
# S3: the `sysRegCallsT` premises from the gap context (decision 142: `PerfOffAt`, EL3 sys traps)

`S3Hyp.pmuUserOff` (decision 45) gives `PerfUserAccessOff` at the cycle start. `PMUSERENR_EL0` is kept by the cycle
prefix (`reachFetch_b64`), the fetch and the instruction setup (`setupStable_b64`; it is none of the five
bookkeeping registers), and by the form's own writes: a gap footprint `execWritesFp (ws ++ callWrites cs)` with
`ws ⊆ takenLocs` lies in `takenLocs ++ CycleAmbient.tail ++ [monitor, RC, SEE]`, which does not contain it.
So the `sysRegCallsT` binder's `GapCtx W sX` already implies burn-5's `PerfOffAt W sX`
(`∀ u, ExecInvW W sX u → PerfUserAccessOff u`); no binder change is needed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Copying a location other than `bBitVec_64 k` keeps the 64-bit bank register `k`. -/
theorem copy_b64 (l : Loc) (a b : Regs) (k : Bank_BitVec_64) (h : l ≠ .bBitVec_64 k) :
    (l.copy a b).bank_BitVec_64 k = b.bank_BitVec_64 k := by
  cases l
  case bBitVec_64 k' =>
    have hk : k ≠ k' := fun e => h (by rw [e])
    exact RegMap.set_ne _ _ hk
  case field f => cases f <;> rfl
  all_goals rfl

/-- Restoring a footprint that avoids `bBitVec_64 k` keeps the 64-bit bank register `k`. -/
theorem restore_b64 (fp : Footprint) (a b : Regs) (k : Bank_BitVec_64) (h : Loc.bBitVec_64 k ∉ fp) :
    (fp.restore a b).bank_BitVec_64 k = b.bank_BitVec_64 k := by
  induction fp generalizing b with
  | nil => rfl
  | cons l fp ih =>
      have hh : Loc.bBitVec_64 k ≠ l ∧ Loc.bBitVec_64 k ∉ fp := by
        simpa only [List.mem_cons, not_or] using h
      change (Footprint.restore fp a (l.copy a b)).bank_BitVec_64 k = b.bank_BitVec_64 k
      rw [ih _ hh.2, copy_b64 _ _ _ _ (Ne.symm hh.1)]

/-- A call state keeps every 64-bit bank register outside the footprint. -/
theorem execInvW_b64 {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) (k : Bank_BitVec_64)
    (h : Loc.bBitVec_64 k ∉ W) : u.regs.bank_BitVec_64 k = sX.regs.bank_BitVec_64 k := by
  have := congrArg (fun r : Regs => r.bank_BitVec_64 k) hI.2
  rw [restore_b64 _ _ _ _ h] at this
  exact this

private theorem pmu_not_gapFp {ws : List Loc} {cs : List CallKind} (hws : ∀ l ∈ ws, l ∈ Cycle.takenLocs) :
    Loc.bBitVec_64 .PMUSERENR_EL0 ∉ execWritesFp (ws ++ callWrites cs) := fun hb => by
  have h := mem_gapFp hws hb
  revert h
  decide +kernel

/-- `PMUSERENR_EL0` at the pre-decode state is its cycle-start value. -/
theorem pmu_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    sX.regs.bank_BitVec_64 .PMUSERENR_EL0 = s.regs.bank_BitVec_64 .PMUSERENR_EL0 := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  have hP4 := reachFetch_b64 H hRF .PMUSERENR_EL0
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have st := setupStable_b64 .PMUSERENR_EL0 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [userMid_stable st sF .__A64 w hStepF hMid, hRegsF]
  exact (st.fetch _ _).trans hP4

/-- **Decision 142 premise check**: the gap context gives `PerfOffAt W sX`
(`∀ u, ExecInvW W sX u → PerfUserAccessOff u`, burn-5's `S3SysPerfOffDefs.PerfOffAt`, unfolded). -/
theorem perfOffAt_of_gapCtx {W : Footprint} {sX : State} (hC : GapCtx W sX) :
    ∀ u : State, ExecInvW W sX u → PerfUserAccessOff u := by
  intro u hI
  obtain ⟨_, s, _, _, _, _, _, H, hReach⟩ := hC.reach
  obtain ⟨ws, cs, rfl, hws⟩ := hC.foot
  have hu := execInvW_b64 hI .PMUSERENR_EL0 (pmu_not_gapFp hws)
  have hX := pmu_reachExec H.toS3HypBase hReach
  have h0 : PerfUserAccessOff s := H.pmuUserOff
  unfold PerfUserAccessOff at h0 ⊢
  show u.regs.bank_BitVec_64 .PMUSERENR_EL0 &&& 0x3D#64 = 0#64
  rw [hu, hX]
  exact h0


/-- **Decision 142, EL3 system-register trap (`ec = 24`)**: `AArch64_SystemAccessTrap 3 24` from a call state ends
in a taken EL3 entry, under the gap footprint (as `el3Traps_of_gapFp` does for `ec = 7`). -/
theorem el3SysTrap24_of_gapFp {W : Footprint} {sX u : State}
    (hF : ∃ (ws : List Loc) (cs : List CallKind), W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs)
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc (.systemAccessTrap 3#2 24)).run u) := by
  have hW3 := writeFpOK3_of_gapFp hF hW
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have hExec := hEW.1
  have h3 := haveEL3_of_execInvW hI
  have hNo2 : (3#2 : BitVec 2) = 2#2 → (el2Enabled u).1 = true := fun h => absurd h (by decide)
  change RunOK2 _ _ _ (Exc.run (.systemAccessTrap 3#2 24) u)
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    systemTrapClasses_handoff 3#2 24 u hExec.1.user.el0 (by decide) h3 hExec.1.user.aarch64
      hExec.1.user.aa64el0 (Or.inr (Or.inr rfl))
  have hKindL : EntryLivenessKindExt rec.exceptype :=
    Or.inl (by rcases hKind with hk | hk | hk <;> (rw [hk]; exact (entryLivenessKind_iff _).2 (by simp)))
  have hRepFar : Exception.reportsFar rec.exceptype = false := by
    rcases hKind with hk | hk | hk <;> (rw [hk]; rfl)
  exact runOK2_of_take hW hW3 ha64 hI 3#2 (Or.inr (Or.inr rfl)) rec _ 0 before same h3 hNo2
    hKindL hNoPa hRepFar hRouted

/-- `el3SysTrap24_of_gapFp` from the gap context (`GapCtx.foot`). -/
theorem el3SysTrap24_of_gapCtx {W : Footprint} {sX u : State} (hC : GapCtx W sX) (hW : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc (.systemAccessTrap 3#2 24)).run u) :=
  el3SysTrap24_of_gapFp hC.foot hW ha64 hI


/-! ## The gap footprint's upper bound (for frame side conditions such as pipeline's `dbgW`) -/

/-- Every location a gap footprint can contain. -/
def gapFpBound : List Loc :=
  Cycle.takenLocs ++ CycleAmbient.tail ++ [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE]

theorem mem_gapFpBound_of_gapCtx {W : Footprint} {sX : State} (hC : GapCtx W sX) : ∀ l ∈ W, l ∈ gapFpBound := by
  obtain ⟨ws, cs, rfl, hws⟩ := hC.foot
  exact fun l hl => mem_gapFp hws hl

/-- A location list disjoint from `gapFpBound` (a closed `decide` fact) is disjoint from every gap footprint. -/
theorem noOverlap_of_gapCtx {W : Footprint} {sX : State} (hC : GapCtx W sX) {L : List Loc}
    (hL : ∀ k ∈ L, ∀ l ∈ gapFpBound, UserView.LocAlg.overlap k l = false) :
    ∀ k ∈ L, ∀ l ∈ W, UserView.LocAlg.overlap k l = false :=
  fun k hk l hl => hL k hk l (mem_gapFpBound_of_gapCtx hC l hl)


/-! ## The census readiness atoms at the fetch state (pipeline's `dbg`) -/

/-- `CensusReady` at the pre-decode state, from the gap context (the census part of `userReady_of_reachExec`, which
needs no form). Gives the sysreg dispatch's `dbg : DebugResourcesWellFormed sX.regs` as `.debugResources`. -/
theorem censusReady_of_gapCtx {W : Footprint} {sX : State} (hC : GapCtx W sX) : CensusReady sX.regs := by
  obtain ⟨inv, s, c, acc, sF, drawn, w, H0, hReach⟩ := hC.reach
  have H := H0.toS3HypBase
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, -⟩ := s4_chain inv s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal
    H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have tr : ∀ {α : Type} {p : Regs → α}, SetupStable p → p sX.regs = p s4.regs := fun st => by
    have h1 := userMid_stable st sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans (st.fetch s4 _)
  have hFI : sX.regs.FeatureImpl = s4.regs.FeatureImpl := tr setupStable_featureImpl
  have hInt : sX.regs.bank_Int = s4.regs.bank_Int := tr setupStable_bIntAll
  have b64 : ∀ k : Bank_BitVec_64, k ≠ .PMCCNTR_EL0 → k ≠ .PMOVSCLR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMICNTR_EL0 → k ≠ .SPESampleEvents → sX.regs.bank_BitVec_64 k = s4.regs.bank_BitVec_64 k :=
    fun k h1 h2 h3 h4 h5 => tr (setupStable_b64 k h1 h2 h3 h4 h5)
  exact censusReady_of_fields (r1 := s4.regs) hFI hInt
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    hU4.census

/-! ## SVE / SME access traps to EL3 (`ec = 25`, `29`) -/

/-- Classes 25 and 29 are plain `ExceptionSyndrome` records (as class 0 in `scalarSystemSyndrome_keeps`). -/
private theorem sveSmeSyndrome_keeps (word : BitVec 32) (ec : Int) (s : State) (supported : ec = 25 ∨ ec = 29) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word ec) s record ∧
      (record.exceptype = .Exception_SVEAccessTrap ∨ record.exceptype = .Exception_SMEAccessTrap) ∧
      record.pavalid = false := by
  rcases supported with rfl | rfl
  · exact ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl, rfl⟩
  · exact ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, Or.inr rfl, rfl⟩

/-- `systemTrapClasses_handoff` for classes 25 and 29 (same proof, the SVE / SME syndrome). -/
theorem sveSmeTrap_handoff (target : BitVec 2) (ec : Int) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) (supported : ec = 25 ∨ ec = 29) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      (record.exceptype = .Exception_SVEAccessTrap ∨ record.exceptype = .Exception_SMEAccessTrap) ∧
        record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  have gate : (do
    if ((← do (pure ((← do (HaveEL target)) && ((target != EL0) : Bool)))) : Bool)
    then do
      let p ← readReg Register.PSTATE
      pure (BitVec.toNat target ≥b BitVec.toNat p.EL)
    else pure false : SailM Bool) s = .ok true s := by
    have level := IsaWitness.Std.Regime.haveEL_run target s
    rw [available] at level
    have nonzero : (target != EL0) = true := by simpa using upper
    have lower : (BitVec.toNat target ≥b BitVec.toNat EL0) = true := by
      change decide (target.toNat ≥ 0) = true
      simp
    simp only [bind, EStateM.bind, pure, EStateM.pure, level, nonzero,
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t = .ok () t := rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  refine lr (x := ThisInstrAddr 64) stable (pcQuery s) fun v afterPC => ?_
  refine lr (x := ThisInstr ()) afterPC (wordQuery s) fun u stable => ?_
  obtain ⟨record, produced, kind, noPa⟩ := sveSmeSyndrome_keeps (Register.«__ThisInstr».get s.regs) ec u supported
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) ec) (v := record)
    stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, noPa, rfl⟩

/-- **Decision 142, EL3 SVE / SME access traps (`ec = 25`, `29`)**, under the gap footprint. -/
theorem el3SysTrapSveSme_of_gapFp {W : Footprint} {sX u : State} (ec : Int) (hec : ec = 25 ∨ ec = 29)
    (hF : ∃ (ws : List Loc) (cs : List CallKind), W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs)
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc (.systemAccessTrap 3#2 ec)).run u) := by
  have hW3 := writeFpOK3_of_gapFp hF hW
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have hExec := hEW.1
  have h3 := haveEL3_of_execInvW hI
  have hNo2 : (3#2 : BitVec 2) = 2#2 → (el2Enabled u).1 = true := fun h => absurd h (by decide)
  change RunOK2 _ _ _ (Exc.run (.systemAccessTrap 3#2 ec) u)
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    sveSmeTrap_handoff 3#2 ec u hExec.1.user.el0 (by decide) h3 hec
  have hKindL : EntryLivenessKindExt rec.exceptype := by
    rcases hKind with hk | hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
  have hRepFar : Exception.reportsFar rec.exceptype = false := by
    rcases hKind with hk | hk <;> (rw [hk]; rfl)
  exact runOK2_of_take hW hW3 ha64 hI 3#2 (Or.inr (Or.inr rfl)) rec _ 0 before same h3 hNo2
    hKindL hNoPa hRepFar hRouted

/-- **Decision 142, `EL3SysTrapsAt` from the gap context**: every EL3 system-access trap burn-5's `EL3SysTrap`
admits (`ec ∈ {24, 25, 29}`) ends in a taken EL3 entry. Unfolded statement of `EL3SysTrapsAt W sX` at
`e = .systemAccessTrap 3#2 ec`. -/
theorem el3SysTrap_of_gapCtx {W : Footprint} {sX u : State} (hC : GapCtx W sX) (hW : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (ec : Int) (hec : ec = 24 ∨ ec = 25 ∨ ec = 29) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc (.systemAccessTrap 3#2 ec)).run u) := by
  rcases hec with rfl | hec
  · exact el3SysTrap24_of_gapFp hC.foot hW ha64 hI
  · exact el3SysTrapSveSme_of_gapFp ec hec hC.foot hW ha64 hI

end

end IsaWitness.Std.Cycle.Proof
