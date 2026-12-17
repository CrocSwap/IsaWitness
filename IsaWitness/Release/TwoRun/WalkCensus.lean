/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid

/-!
# `Release.TwoRun.WalkCensus`: a user cycle keeps the walk baseline registers (CT0 WalkBase census)

`walkLocs`: the walk-read registers outside the public set that the card's `WalkBase` pins
(`walk64`: stage 2, MPAM, MECID, EL3/POR, debug; `VTTBR_EL2`, `DBGPRCR`, `DBGOSDLR`,
the debug signals, `__apply_effective_shareability`) and the PSTATE fields `pinPS` keeps
(`pinFields`). Not here: `EDSCR`'s low bits and `walkGicSpe` (`GICC_CTLR`, the GIC active/pending
IDs, the SPE sample counters), which a memory read's OK path may write.
* `walkLocs_reach` / `walkLocs_end`: no cycle reach or end footprint overlaps `walkLocs`
  (`decide`).
* `walk_next`: from the card's cycle-start bundle (`S3Rebuild.Start`, as `next_agree`) and the
  word's split obligation `FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ walkLocs) w`
  (per word: `writesOkL`, the calls check and the call footprints avoiding `walkLocs`, as the
  card's `rebuildAvoid ++ btLocs` obligation), a user cycle keeps `walkLocs` from `s` to `t`.
* `walk_profile`, `walk_memRead`: RET's profile footprint and a load's memory-read footprint
  avoid `walkLocs`. The card words' declared writes (`writesOkL walkLocs w`) are the card's,
  alongside its `rebuildAvoid ++ btLocs` check (the same form-list filter).
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
open IsaWitness.Release.Export.CycleKeepsUser (agree_seeReset agree_comp)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
set_option autoImplicit false

/-- The 64-bit walk-read system registers outside the public set. -/
@[expose] def walk64 : List Bank_BitVec_64 :=
  [.VTCR_EL2, .VTTBR, .MPAM0_EL1, ._MPAM1_EL1, .MPAM2_EL2, ._MPAM3_EL3, .MPAMHCR_EL2,
   .MPAMIDR_EL1, .MPAMSM_EL1, .MPAMVPM0_EL2, .MPAMVPM1_EL2, .MPAMVPM2_EL2, .MPAMVPM3_EL2,
   .MPAMVPM4_EL2, .MPAMVPM5_EL2, .MPAMVPM6_EL2, .MPAMVPM7_EL2, .MPAMVPMV_EL2,
   .MECID_P0_EL2, .MECID_P1_EL2, .VMECID_P_EL2, .MECID_A0_EL2, .MECID_A1_EL2, .VMECID_A_EL2,
   .MECID_RL_A_EL3, .MAIR2_EL3, .PIR_EL3, .SCTLR2_EL3, .POR_EL0, .POR_EL1, .POR_EL2, .POR_EL3,
   .MDCCSR_EL0, .OSLSR_EL1, .OSDLR_EL1, .MDCR_EL3, ._SDER32_EL3, .SDER32_EL2, .DBGPRCR_EL1]

/-- The PSTATE fields other than the flags, `BTYPE`, `EL`, `IT`, `SS` and `nRW`. -/
@[expose] def pinFields : List PField :=
  [.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .ZA, .SM, .ALLINT, .IL, .SP, .Q,
   .GE, .SSBS, .J, .T, .E, .M]

/-- The walk baseline locations kept by every card cycle's footprints: all but `EDSCR` and the
GIC / SPE-counter registers (`walkGicSpe`). -/
@[expose] def walkLocs : List Loc :=
  walk64.map .bBitVec_64 ++ pinFields.map .pstate ++
  [.bBitVec_128 ._VTTBR_EL2, .bBitVec_32 ._DBGPRCR, .bBitVec_32 ._DBGOSDLR,
   .bSignal .DBGEN, .bSignal .SPIDEN, .bSignal .RLPIDEN, .bSignal .RTPIDEN,
   .bBool .__apply_effective_shareability]

/-- The rest of the walk baseline apart from `EDSCR`: in the OK-path write set of a memory read
(`memReadOkWrites15`: a GIC CPU-interface access, SPE sampling), so a load's footprint does not
keep them; a separate piece (GIC monotonicity, SPE off). -/
@[expose] def walkGicSpe : List Loc :=
  [.bBitVec_32 .GICC_CTLR, .bVector_Bool_32 .SPESampleCounterPending,
   .bVector_Bool_32 .SPESampleCounterValid, .bOption_InterruptID .__GIC_Active,
   .bOption_InterruptID .__GIC_Pending]

theorem walkLocs_reach :
    ∀ l ∈ walkLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp, x.overlaps l = false := by
  decide +kernel

theorem walkLocs_end : ∀ l ∈ walkLocs, ∀ x ∈ endFp, x.overlaps l = false := by
  decide +kernel

theorem walkLocs_see : ∀ l ∈ walkLocs, (Loc.bInt .SEE).overlaps l = false := by
  decide +kernel

/-- RET's profile footprint avoids `walkLocs`. -/
theorem walk_profile :
    ∀ y ∈ IsaWitness.Release.Export.ProfileCallOk.profileWs, ∀ l ∈ walkLocs,
      y.overlaps l = false := by
  decide +kernel

/-- A load's memory-read footprint avoids `walkLocs`. -/
theorem walk_memRead :
    ∀ y ∈ (IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15 : List Loc), ∀ l ∈ walkLocs,
      y.overlaps l = false := by
  decide +kernel

section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

/-- **WalkBase census.** From the card's cycle-start bundle at `seeReset s` (`S3Rebuild.Start`)
and the word's split obligation over `rebuildAvoid ++ walkLocs`, a user cycle keeps `walkLocs`
from `s` to `t` (the cycle frame `cycle_agree_splitPL` at `walkLocs`, then the SEE reset). -/
theorem walk_next (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ walkLocs) w)
    (hcyc : UserCycle real inv s t) : Agree walkLocs s.regs t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl
  exact agree_comp (agree_seeReset walkLocs_see s)
    (cycle_agree_splitPL walkLocs_reach walkLocs_end (fun _ hl => List.mem_append_right _ hl)
      (fun a b h => userPcall_det a b
        (agree_sub (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl)) h))
      IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS (runScopePT B.H B.hRS)
      (retryScopePT B.H B.hRT) (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr B.H B.hK B.hP)
      B.hfetch hav hcyc)

end

end IsaWitness.Release.TwoRun
