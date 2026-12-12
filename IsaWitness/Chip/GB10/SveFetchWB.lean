/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapDefs
import all IsaWitness.Std.Kit.Translate.Internal.View
public import IsaWitness.Chip.GB10.SveFetchExec
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

open IsaWitness.Std.Leak

theorem sve_fetch_wb {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s) :
    Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20 ∧ WBMap sX := by
  obtain ⟨pa,uo,tr,hm⟩ := (sve_stage_one_entry H reach aligned view).1
  have hIn : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  obtain ⟨s4, hRF, hFetch, hMid⟩ := reach
  obtain ⟨-, -, -, -, -, -, hCfg4, -⟩ := sve_s4_chain s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual
    H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := fun va =>
    (ArchFacts.cfgAtControlLocal sF sX va (agree_transCtl_userMid sF sX w hStepF hMid)).trans
      ((ArchFacts.cfgAtControlLocal s4 sF va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)).trans (hCfg4 va))
  constructor
  · obtain ⟨_,facts⟩ := Translate.Proof.cfgAt_facts ((hCfgX _).trans hIn.cfg)
    obtain ⟨_,old⟩ := Translate.Proof.cfgAt_facts hIn.cfg
    exact facts.regime.trans (old.regime.symm.trans host)
  let sM : State := {s with mem := sX.mem}
  have hTI : TakenInv s sM := by
    cases uo with
    | none => exact takenInv_congr hm rfl (takenInv_refl s)
    | some u =>
      unfold Translate.okResult at tr
      split at tr
      · rename_i pa' attrs ng gp upd eq
        cases tr
        exact takenInv_update (takenInv_refl s) hIn.cfg rfl
          (alt := ⟨.ok pa attrs ng gp, some u⟩) (acc := fetchAccess)
          (by rw [eq]; exact List.mem_singleton_self _) rfl rfl hm
      · cases tr
  intro va c' hcfg ac hf hd alt' ha pa' a' ng gp ho
  have hs := (hCfgX va).symm.trans hcfg
  obtain ⟨alt₀, hAlt, he⟩ := (takenInv_translate hTI hs ac).2 alt' ha pa' a' ng gp ho
  exact wb va c' hs ac hf hd alt₀ hAlt pa' a' ng gp he
end
end IsaWitness.Chip.GB10
