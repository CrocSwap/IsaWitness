/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildDefsFacts
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.WordRunOfCode
public import IsaWitness.Release.Export.RetryScope357
public import IsaWitness.Release.Export.WordScope357Facts
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
/-!
# S3Rebuild R5: the cycle-start bundle at the next cycle (D1746)

At the card's `fullInventory`, from this cycle's bundle at `seeReset s` and one `UserCycle s t`:
- `next_agree`: `Agree rebuildLocs` from `seeReset s` to `seeReset t` (R1 `rebuild_agree`, then the
  SEE reset, which `rebuildLocs` does not contain);
- `next_cfgCarry`, `next_mem`, `next_noStep`, `next_noIllegal`: R1's transports;
- `next_noReset`: R2 `instrCycle_bttKeep` (the SEE reset keeps `Branchtypetaken`);
- `next_kept`: M1a `cycleKeepsUserSplitPT` (`CycleReadyKept` and `userP`), with the M1a
  obligation from the rebuild one (`formAvoidsOkPL_locs_anti`).
The word side is surge's R4 (`wordRun_of_code`, `fetchRun_of_code`) at the next PC's code bytes
(`NextWordFacts`). `s3Rebuild` assembles `L1CycleStartPremises357S` at `seeReset t` and returns
`Start` there, with the next fetch at the code word.

OPEN (named hypotheses of `s3Rebuild`, none a model or chip premise):
- R3: `DataMemoryBacked (seeReset t)` (walk/page/tables; store-free cycles next, the general
  store case later);
- R3 `okLeaf_pa_lt_oa`: taken here as `c.oaBits < 56` in `NextWordFacts.hcfg` (`hpa_of_oa`);
- M1a OPEN (e): the first cycle's `Start` is the card's.
`NextWordFacts.hcode` at `seeReset t` comes from the card's `CodeAt (abiView _)`, so the card shows
the cycle kept its code bytes (the A-F7 footprint and code outside the store footprint; for
store-free cycles this is immediate).
-/
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace IsaWitness.Release.Export.BttKeep
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Cycle.InstrFrame
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}

/-- **An `.instr` user cycle keeps `BttNotReset`** (the S3 bundle at `s` includes
`BttNotReset s.regs`). -/
theorem instrCycle_bttKeep {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hcyc : InstrCycle real inv s t) :
    BttNotReset t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining fullInstance rfl
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid _ _ =>
    obtain ⟨_, _, hreach⟩ := hexec
    rcases hmid with h | ⟨h, hel⟩
    · obtain ⟨hW, sP, hP, hU⟩ := instrOk_phases H hcs hWR hRS hrun hreach hform h
      obtain ⟨⟨hSR, hNS⟩, -⟩ := hW
      obtain ⟨u, t', ev, done, kept, -⟩ := IsaWitness.Std.SveV1.finishRetired ⟨hSR, hNS⟩
      have e1 : EStateM.Result.ok () u = .ok () sP := ev.symm.trans hP
      cases e1
      have e2 : EStateM.Result.ok () t' = .ok () t := done.symm.trans hU
      cases e2
      exact kept
    · obtain ⟨hW, hU⟩ := instrTaken_phases H hcs hWR hRS hrun hreach hform h hel
      obtain ⟨⟨hSR, hNS⟩, -⟩ := hW
      have ep : StepInt.CycleEpilogueReady sMid := by
        refine (cycleEpilogueReady_iff sMid).2 ⟨hSR.off.speIdle, fun _ =>
          (cycleEndRouting_iff sMid).2 ?_⟩
        refine ⟨hNS.1, hNS.2.1, hNS.2.2, hSR.user.noAArch32Above, hSR.user.aa64el0,
          ?_, hSR.off.mdscr.1⟩
        rw [hSR.user.el0]
        exact fun disabled => False.elim ((by decide : _ ≠ _) disabled)
      obtain ⟨t', done, kept, -⟩ :=
        IsaWitness.Std.SveV1.finishTaken ep hSR.btt
      have e2 : EStateM.Result.ok () t' = .ok () t := done.symm.trans hU
      cases e2
      exact kept

end IsaWitness.Release.Export.BttKeep

open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Assumptions.WordPremises357S
open IsaWitness.Release.Export.Memory.Translation.Scope357
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open IsaWitness.Release.Export.WordRunOfCode
open IsaWitness.Release.Instruction.Translation.Scope357
namespace IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Export.CycleKeepsUser IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Std.Release IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

/-- `SEE` is not in the rebuild list. -/
theorem see_rebuildLocs : ∀ l ∈ rebuildLocs, (Loc.bInt .SEE).overlaps l = false := by
  intro l hl
  have h : (rebuildLocs.all fun l => !(Loc.bInt .SEE).overlaps l) = true := by decide +kernel
  simpa using List.all_eq_true.1 h l hl

section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

/-- The rebuild frame from `seeReset s` to `seeReset t`. -/
theorem next_agree (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    Agree rebuildLocs (seeReset s).regs (seeReset t).regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    s3V2Facts_of_remaining fullInstance rfl
  exact agree_comp (rebuild_agree IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS
    (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT) B.hfetch hav B.hK B.hP hcyc)
    (agree_seeReset see_rebuildLocs t)

theorem next_cfgCarry (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    CfgCarry (seeReset t) :=
  cfgCarry_of_agree (next_agree B hav hcyc) (cfgCarry_of_hyp B.H)

theorem next_noStep (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    (seeReset t).regs.PSTATE.SS = 0#1 :=
  (pstate_SS_of_agree (next_agree B hav hcyc)).symm.trans B.H.noStep

theorem next_noIllegal (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    (seeReset t).regs.PSTATE.IL = 0#1 :=
  (pstate_IL_of_agree (next_agree B hav hcyc)).symm.trans B.H.hnoIllegal

theorem next_mem (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    Mem.Store.MemPremises (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hC := next_cfgCarry B hav hcyc
  exact ⟨hC.lse2, hC.noMTE2, noAlignCheck_of_agree (next_agree B hav hcyc) B.H.ready.el0
    B.H.ready.noAArch32Above ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩

theorem next_noReset (B : Start real inv s c acc w sF)
    (hcyc : UserCycle real inv s t) :
    BttNotReset (seeReset t).regs := by
  have h := IsaWitness.Release.Export.BttKeep.instrCycle_bttKeep (t := t)
    B.H B.hcs B.hWR B.hRS hcyc
  exact h

end

/-! ### The next word (surge R4 inputs) and the assembly -/

end IsaWitness.Release.Export.S3Rebuild
