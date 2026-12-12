/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs
import all IsaWitness.Std.Cycle.Proof.S3SysRegPremises
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Outcome

/-!
# Decision 313 (DISPRES W10): `SpmOffAt` from a kernel-maintained configuration atom

`SpmOffAt W sX` (EL0 system-PMU access off at every call state, `MDSCR_EL1.EnSPM = 0`) is not a chip fact: the
model's system-register dispatcher calls the SPMU handlers on the encoding alone and the handlers read
`MDSCR_EL1.EnSPM` (bit 34) at EL0 with no `FEAT_SPMU` test, while the register bank does not enforce RES0. So the
fact is a kernel-maintained configuration atom read from the real state, of the same class as `MDSCR_EL1` bits 0
(SS) and 15 (MDE): Linux keeps `EnSPM = 0`, and GB10 has no `FEAT_SPMU` (the bit is RES0 there).

New files only (decision 313): `kernelMaintainedCfgAtomsV2` is the old atom list plus `MDSCR_EL1[34] = 0`, and
`KernelMaintainedCfgV2` is `KernelMaintainedCfg` plus that atom. The bridge carries the atom from the cycle start
along `ReachExec` (the cycle prefix, fetch and setup do not write `MDSCR_EL1`) and through every call state (the gap
footprint excludes `MDSCR_EL1`), giving `SpmOffAt`. `GapCtxV2` is `GapCtx` whose cycle start also satisfies
`KernelMaintainedCfgV2`; W11's land theorem takes `KernelMaintainedCfgV2` in place of `KernelMaintainedCfg`.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The EL0 system-PMU access atom: `MDSCR_EL1.EnSPM` (bit 34) is `0`. -/
def enSpmAtom : Atom := .sys64 .MDSCR_EL1 34 1 0#1

/-- (decision 313) The kernel-maintained configuration atoms, v2: v1's plus `MDSCR_EL1.EnSPM = 0`. -/
def kernelMaintainedCfgAtomsV2 : Ctx := kernelMaintainedCfgAtoms ++ [enSpmAtom]

/-- (decision 313) The kernel-maintained configuration, v2: v1's, and EL0 access to the system PMU is off
(`MDSCR_EL1.EnSPM = 0`, the Linux value; RES0 on GB10, which has no `FEAT_SPMU`). -/
structure KernelMaintainedCfgV2 (r : Regs) : Prop extends KernelMaintainedCfg r where
  enSpm : enSpmAtom.holds r = true

theorem KernelMaintainedCfgV2.atomsV2 {r : Regs} (h : KernelMaintainedCfgV2 r) :
    kernelMaintainedCfgAtomsV2.Holds r := by
  intro a ha
  rcases List.mem_append.1 ha with h1 | h1
  · exact h.atoms a h1
  · simp only [List.mem_singleton] at h1
    subst h1
    exact h.enSpm

/-- The v2 atoms give the v2 configuration from the v1 one. -/
theorem KernelMaintainedCfgV2.of_atomsV2 {r : Regs} (h1 : KernelMaintainedCfg r)
    (h2 : kernelMaintainedCfgAtomsV2.Holds r) : KernelMaintainedCfgV2 r :=
  { h1 with enSpm := h2 enSpmAtom (List.mem_append_right _ (List.mem_singleton_self _)) }

/-- The atom is `SpmUserAccessOff`. -/
theorem spmUserAccessOff_of_cfgV2 {s : State} (h : KernelMaintainedCfgV2 s.regs) :
    SysGen.SpmUserAccessOff s := by
  have e : (s.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 34 1 = 0#1 := by
    simpa [enSpmAtom, Atom.holds] using h.enSpm
  unfold SysGen.SpmUserAccessOff _get_MDSCR_EL1_Type_EnSPM
  simp only [Register.MDSCR_EL1, Regs.ref_BitVec_64]
  exact e

private theorem mdscr_not_gapFp {ws : List Loc} {cs : List CallKind} (hws : ∀ l ∈ ws, l ∈ Cycle.takenLocs) :
    Loc.bBitVec_64 .MDSCR_EL1 ∉ execWritesFp (ws ++ callWrites cs) := fun hb => by
  have h := mem_gapFp hws hb
  revert h
  decide +kernel

/-- `MDSCR_EL1` at the pre-decode state is its cycle-start value. -/
theorem mdscr_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    sX.regs.bank_BitVec_64 .MDSCR_EL1 = s.regs.bank_BitVec_64 .MDSCR_EL1 := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  have hP4 := reachFetch_b64 H hRF .MDSCR_EL1
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have st := setupStable_b64 .MDSCR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [userMid_stable st sF .__A64 w hStepF hMid, hRegsF]
  exact (st.fetch _ _).trans hP4

/-- **(decision 313) `SpmOffAt` from the v2 configuration at the cycle start**, at a gap footprint. -/
theorem spmOffAt_of_reach {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (hcfg : KernelMaintainedCfgV2 s.regs)
    {ws : List Loc} {cs : List CallKind} (hws : ∀ l ∈ ws, l ∈ Cycle.takenLocs) :
    SysGen.SpmOffAt (execWritesFp (ws ++ callWrites cs)) sX := fun u hI => by
  have hu := execInvW_b64 hI .MDSCR_EL1 (mdscr_not_gapFp hws)
  have hX := mdscr_reachExec H hReach
  have h0 := spmUserAccessOff_of_cfgV2 hcfg
  unfold SysGen.SpmUserAccessOff at h0 ⊢
  simp only [Register.MDSCR_EL1, Regs.ref_BitVec_64] at h0 ⊢
  rw [hu, hX]
  exact h0

/-- **(decision 313) The gap context, v2**: `GapCtx` whose cycle start also has the v2 kernel configuration. -/
structure GapCtxV2 (W : Footprint) (sX : State) : Prop where
  reach : ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc0 : AccessDescriptor)
      (sF : State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32),
      S3Hyp inv s c acc0 ∧ ReachExec s sF sX drawn w ∧ KernelMaintainedCfgV2 s.regs
  foot : ∃ (ws : List Loc) (cs : List CallKind),
      W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ takenLocs

theorem GapCtxV2.toGapCtx {W : Footprint} {sX : State} (h : GapCtxV2 W sX) : GapCtx W sX := by
  obtain ⟨inv, s, c, acc0, sF, drawn, w, H, hR, -⟩ := h.reach
  exact ⟨⟨inv, s, c, acc0, sF, drawn, w, H, hR⟩, h.foot⟩

/-- `GapCtxV2` at the form's footprint, from the S3 hypothesis, the reach, the census's `Writes ⊆ takenLocs` and the
v2 configuration at the cycle start. -/
theorem gapCtxV2_of_run {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc0 : AccessDescriptor} {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3Hyp inv s c acc0) (hReach : ReachExec s sF sX drawn w) (hcfg : KernelMaintainedCfgV2 s.regs)
    (ws : List Loc) (cs : List CallKind) (hWs : ∀ l ∈ ws, l ∈ takenLocs) :
    GapCtxV2 (execWritesFp (ws ++ callWrites cs)) sX :=
  ⟨⟨inv, s, c, acc0, sF, drawn, w, H, hReach, hcfg⟩, ⟨ws, cs, rfl, hWs⟩⟩

/-- **(decision 313) `SpmOffAt` from the v2 gap context**: no `SpmOffAt` premise is left. -/
theorem spmOffAt_of_gapCtxV2 {W : Footprint} {sX : State} (hC : GapCtxV2 W sX) : SysGen.SpmOffAt W sX := by
  obtain ⟨_, s, _, _, _, _, _, H, hReach, hcfg⟩ := hC.reach
  obtain ⟨ws, cs, rfl, hws⟩ := hC.foot
  exact spmOffAt_of_reach H.toS3HypBase hReach hcfg hws

/-! ## The land premise (decision 315) -/

/-- **(decision 315) The land premise**: every cycle start meeting the S3 hypothesis has `MDSCR_EL1.EnSPM = 0`
(the D313 kernel-maintained configuration atom, read from the real state; Linux value 0, RES0 on GB10). It replaces
the dispRes premise `SpmOffAt` and is discharged at L4 like `MDSCR_EL1` bits 0 and 15. -/
def SpmCfgAtStart : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
    S3Hyp inv s c acc → enSpmAtom.holds s.regs = true

/-- The v2 configuration at an S3 cycle start, from the land premise and the v1 configuration in `S3Hyp`. -/
theorem kernelMaintainedCfgV2_of_spmCfg (hspm : SpmCfgAtStart) {inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3Hyp inv s c acc) : KernelMaintainedCfgV2 s.regs :=
  { H.ready.cfg.software with enSpm := hspm inv s c acc H }

/-- **(decision 315)** Under the land premise every `GapCtx` is a `GapCtxV2`. -/
theorem gapCtxV2_of_gapCtx (hspm : SpmCfgAtStart) {W : Footprint} {sX : State} (hC : GapCtx W sX) :
    GapCtxV2 W sX := by
  obtain ⟨inv, s, c, acc0, sF, drawn, w, H, hR⟩ := hC.reach
  exact ⟨⟨inv, s, c, acc0, sF, drawn, w, H, hR, kernelMaintainedCfgV2_of_spmCfg hspm H⟩, hC.foot⟩

/-- **(decision 315)** `SpmOffAt` from a `GapCtx` under the land premise (the V1-hook form W11 needs). -/
theorem spmOffAt_of_spmCfg (hspm : SpmCfgAtStart) {W : Footprint} {sX : State} (hC : GapCtx W sX) :
    SysGen.SpmOffAt W sX :=
  spmOffAt_of_gapCtxV2 (gapCtxV2_of_gapCtx hspm hC)

end IsaWitness.Std.Cycle.Proof
