/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.IscLdpArm
public import IsaWitness.Release.Export.CardW11
public import IsaWitness.Release.Export.CardProgress
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Release.Export.SveV1Closed
/-!
# `Release.Export.S3HypFullGBundles`: S3 start bundle + user cycle + reach, at two real states

The shared S3HypFullG joint instances (boss 2026-12-17 10:05Z, surge single builder), for the
D2049 witnesses of claims that need `S3HypFullG` together with a real `ReachExec` (sve-b's rows;
see `D2049.S3HypFullGRows`). Each bundle is ONE state where `S3Rebuild.Start` (S3HypFullG +
CfgScope + WitnessedRetry + run/retry scope + fetch + CycleReadyKept + userP), a `UserCycle`
and a `ReachExec` of the fetched word's decode hold together, for every lawful `real`:
* `w11Bundle`: W11 (`W11.st`, `ADD X0, X0, #0`), with the rebuild obligation
  `formAvoidsOkPL_rebuild_W11`; from `start_of_entry_W11` and `CardW11.userCycle_w11`.
* `stSBundle`: `IscSealWitness.stS` (`ldp x8, x9, [x0, #8]` at `0x48`), from
  `IscLdpArm.ldpW0_arm` and `CardCore.progress_of_code` (`quietS`, `code_stS`, `nonRaiserS`).
`InstrDetail` is the `.instr` outcome's content (execution point, form run, end step; the
`__TopLevel` equation is `UserCycle`'s first conjunct); the `ReachExec` is its `hexec`: a
`UserCycle` excludes every `CycleExc`, and
the outcome's fetch is the bundle's (`Start.hfetch`), so its word is the bundle's word.
The CT0 entry `stK` is `S3HypFullGWitness.start_stK`.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Release.Export.S3HypFullGBundles
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildStartW11
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open Sail ArmFull ArmFull.Functions IsaWitness.Release
open IsaWitness.Release.Export

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The `.instr` content of a cycle from `u` to `t` whose fetched word is `w`: the decoded form's
execution point `sX`/`sExec`, the reach of `sX`, the form's run to `sMid` (or a taken exception
ending at EL0), and the end-of-instruction step to `t` (`CycleOutcome.instr`'s fields). -/
def InstrDetail (real : Type) [SailReal real] (inv : InventoryWitnesses) (u t : State)
    (w : BitVec 32) : Prop :=
  ∃ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ExecForm real inv w sX sExec d cs ∧ (∃ sF drawn, ReachExec u sF sX drawn w) ∧
    ((cs.prog real d.fields).run sExec = .ok () sMid ∨
      ((cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid ∧
        sMid.regs.PSTATE.EL = 0#2)) ∧
    EndOfInstructionPost sMid t

/-- An instruction cycle whose fetch returns `(A64, w)` has `InstrDetail` for `w`. -/
private theorem detail_of_instrCycle {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {u t sF : State} {w : BitVec 32} (hcyc : InstrCycle real inv u t)
    (hf : __FetchInstr u.regs._PC u = .ok (.__A64, w) sF) : InstrDetail real inv u t w := by
  obtain ⟨-, out, noExc, -⟩ := hcyc
  cases out with
  | instr w' sFetch sX sExec sMid d c hform hfetch hexec hmid hend hel =>
    rw [hf] at hfetch
    cases hfetch
    exact ⟨sX, sExec, sMid, d, c, hform, hexec, hmid, hend⟩
  | exc cls h => exact absurd h (noExc cls)

private theorem reach_of_detail {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {u t : State} {w : BitVec 32} (h : InstrDetail real inv u t w) :
    ∃ sF' sX drawn, ReachExec u sF' sX drawn w := by
  obtain ⟨sX, -, -, -, -, -, ⟨sF', drawn, r⟩, -⟩ := h
  exact ⟨sF', sX, drawn, r⟩

section W11
open IsaWitness.Release.L6.L3A.W11

/-- **The W11 bundle.** At `W11.st` (its own SEE reset), word `ADD X0, X0, #0`: the S3 start
bundle, the rebuild obligation, a user cycle, and a reach of the word's decode, jointly. -/
theorem w11Bundle (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF t sF' sX : State)
      (drawn : __InstrEnc × BitVec 32),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory st c acc 0x91000000#32 sF ∧
      FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
        rebuildAvoid 0x91000000#32 ∧
      UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory st t ∧
      InstrDetail real IsaWitness.Release.Export.L6Retry.fullInventory (seeReset st) t
        0x91000000#32 ∧
      ReachExec (seeReset st) sF' sX drawn 0x91000000#32 := by
  have hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 real
  rw [hw] at B
  obtain ⟨t, hcyc⟩ := IsaWitness.Release.Export.CardW11.userCycle_w11 real
  have hd := detail_of_instrCycle hcyc B.hfetch
  obtain ⟨sF', sX, drawn, r⟩ := reach_of_detail hd
  exact ⟨c, acc, sF, t, sF', sX, drawn, B, formAvoidsOkPL_rebuild_W11, hcyc, hd, r⟩

end W11

section StS
open IsaWitness.Release.Export.IscSealWitness IsaWitness.Release.Export.IscLdpArm

theorem quietS : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend stS.regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> decide +kernel

theorem nonRaiserS :
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord 0xa940a408#32 = true := by
  decide +kernel

/-- **The `stS` bundle.** At `IscSealWitness.stS` (its own SEE reset), word
`ldp x8, x9, [x0, #8]`: the S3 start bundle, a user cycle, and a reach of the word's decode. -/
theorem stSBundle (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF t sF' sX : State)
      (drawn : __InstrEnc × BitVec 32),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory stS c acc 0xa940a408#32 sF ∧
      UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory stS t ∧
      InstrDetail real IsaWitness.Release.Export.L6Retry.fullInventory (seeReset stS) t
        0xa940a408#32 ∧
      ReachExec (seeReset stS) sF' sX drawn 0xa940a408#32 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, acc, sF, B, hok⟩ := ldpW0_arm real
  have hst := seeReset_stS
  have H := B.H
  rw [hst] at H
  have hIn : InScope stS stS.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF stS :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [pc]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw : fetchWord? stS stS.regs._PC = some 0xa940a408#32 := by
    rw [← hw]; exact fetchWord_of_code code_stS
  obtain ⟨t, hcyc⟩ :
      ∃ t, UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory stS t :=
    progress_of_code B.H B.hcs B.hWR B.hRS (by rw [hst]; exact quietS) 0xa940a408#32
      (by rw [hst]; exact hfw) (by rw [hst]; exact sc) (by rw [hst]; exact hok)
      nonRaiserS (fun _ _ h => h)
  have hd := detail_of_instrCycle hcyc B.hfetch
  obtain ⟨sF', sX, drawn, r⟩ := reach_of_detail hd
  exact ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, hd, r⟩

end StS

end IsaWitness.Release.Export.S3HypFullGBundles
