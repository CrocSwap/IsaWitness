/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.W1SealStart
public import IsaWitness.Release.Export.SvcCycle
public import IsaWitness.Release.Export.CardProgress
public import IsaWitness.Release.Export.L6SveObserver
public import IsaWitness.ModelIface.Step.Export.L6Svc
public import IsaWitness.ModelIface.Step.Export.L6SyncEnd
public import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.Release.Export.SveV1Closed
import Sail.AbstractRealRat
/-!
# IsaWitness.Release.Export.W1SealCycle

The seal witness's first cycle (contract W1, D2049): IsaWitness's `SvcCycle.svcCycle` instantiated
at the seal's first state `stP` (`W1State`), so its hypotheses are jointly satisfiable at a real
state. From `stP` (`SVC #0` at PC 0) the Sail cycle runs and ends in an SVC exception entry
(`ESR.EC = 0x15`) to EL1/EL2, with `stP`'s EL0 configuration at every VA, its memory, and its
projected registers with the PC advanced by 4.

The hypotheses come from `W1Start.start_stP` (the S3 hypotheses, `CfgScope`, the run scope), the
SVC word (`observedView` with the quiet interrupt poll `quiet_cycleTakePending` and the code
bytes `code_stP`), and facts decided on `stP`: `BTYPE = 0`, `E2H = TGE = 1`, the EL20 regime, and a
fetch walk at PC 0 with no access-flag/dirty update. Instances: the closed `SveV1Closed` ones.

LABEL: `stP` is a concrete SYNTHETIC seal prefix (`SVC #0; MOVZ X0, #4; MOVZ X1, #0; SVC #0` on
W11's tables at VA 0), not the deployed `v1_seal` sequence at image addresses. This is joint
satisfiability of `svcCycle`'s hypotheses (D2049), not a trace of the deployed binary. Only the
fetch walk without an access-flag update is exercised (`noUpd` holds at `stP`).
-/
@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.W1Seal
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

theorem btype0 : stP.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
theorem svcHost : IsaWitness.Std.Release.SvcHost stP := ⟨by decide +kernel, tge⟩

private def noUpdChk : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa =>
    (Translate.translate cc byteP (Translate.accessOf aa true) 0#64).alts.all (·.update.isNone)
  | _, _ => false

set_option maxHeartbeats 4000000 in
private theorem noUpdChecked : noUpdChk (cfgAt stP 0#64) (ifetchAcc stP) = true := by
  decide +kernel

/-- The fetch walk at `stP`'s PC performs no access-flag/dirty update. -/
private theorem noUpd {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stP stP.regs._PC = some c)
    (ha : ifetchAcc stP = some acc) :
    ∀ alt ∈ (Translate.translate c (Translate.memOf stP) (Translate.accessOf acc true)
      stP.regs._PC).alts, alt.update = none := by
  have h := noUpdChecked
  rw [pc] at hc ⊢
  rw [hc, ha] at h
  rw [mem]
  intro alt hm
  simp only [noUpdChk, List.all_eq_true] at h
  exact Option.isNone_iff_eq_none.mp (h alt hm)

theorem quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend stP.regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> decide +kernel

theorem user : Debug.UserCtx stP :=
  ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩

/-- The first cycle at `stP` fetches `SVC #0`. -/
theorem svcWord {c : Translate.Cfg} {acc : AccessDescriptor}
    (FH : IsaWitness.Std.SveV1.FetchHyp stP c acc) :
    IsaWitness.Std.Release.Boundary.cycleSvcWord stP = some 0xd4000001#32 := by
  have noNmi : featureAt stP.regs .FEAT_NMI = false := by decide +kernel
  obtain ⟨req, s1, draw, poll, _⟩ :=
    IsaWitness.Release.Export.CardProgress.quiet_cycleTakePending user noNmi quiet
  have installed := IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code_stP
  rw [svc_word] at installed
  have aligned : stP.regs._PC.toNat % 4 = 0 := by rw [pc]; rfl
  have obs := (IsaWitness.Std.SveV1.observedView FH draw poll aligned).mpr installed
  unfold IsaWitness.Std.Release.Boundary.cycleSvcWord
  rw [obs]
  rfl

section Cycle
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.missingSysValid
/-- The closed `S3V2Top.Facts` at `fullInventory` (`SveV1Closed.s3V2Top_Facts`, `canon_eq_full`). -/
local instance s3V2Facts_full :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory := by
  rw [← SvebM1b.canon_eq_full SveV1Closed.I0 rfl]
  exact SveV1Closed.s3V2Top_Facts

/-- **W1, D2049**: `svcCycle` at the seal's first state `stP`: the `SVC #0` cycle runs and ends in
an SVC exception entry (EC `0x15`) to EL1/EL2 with `stP`'s EL0 configuration and memory, and
`stP`'s projected registers with the PC advanced by 4.

Scope (reviewer-2, D2169): the memory conclusion is `svcCycle`'s, i.e. the `noUpd` case, where
`stP`'s code leaf already has `AF = 1` and the fetch writes no descriptor. A consumer that needs
memory equality across the SVC in general must use `svcCycle_af` at an `AF = 0` variant of `stP`
(follow-up W1-AF, owner surge, after launch-1's `SvcCycleAF` is repinned). -/
theorem svcCycle_stP (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ v, (__TopLevel (real := real) () : SailM Unit) stP = .ok () v ∧
      (v.regs.PSTATE.EL = EL1 ∨ v.regs.PSTATE.EL = EL2) ∧
      ((IsaWitness.Std.Release.Boundary.entryEsr v).toNat >>> 26) % 64 = 21 ∧
      (projRegs v).pc - 4#64 = (projRegs stP).pc ∧
      (∀ va, Translate.cfgAt v va = Translate.cfgAt stP va) ∧ v.mem = stP.mem := by
  obtain ⟨c, acc, sF, B⟩ := start_stP real
  have H := B.H
  have hcs := B.hcs
  have hRS := B.hRS
  rw [seeReset_stP] at H hcs hRS
  have FH : IsaWitness.Std.SveV1.FetchHyp stP c acc :=
    ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep, H.hnoReset, H.hnoIllegal, H.syncCfg,
      H.nonSecure, H.hdataBacked⟩
  have hIn : Translate.InScope stP stP.regs._PC acc c := by cases H.tr <;> assumption
  exact IsaWitness.Release.Export.SvcCycle.svcCycle (real := real)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr H hcs hRS svcHost
    (by rw [svcWord FH]; exact Option.some_ne_none _) btype0 regime (noUpd hIn.cfg H.hacc)

/-- `svcWord`'s hypothesis holds: `FetchHyp` at `stP` from the first cycle's `Start`
(`start_stP` at `real := Rat`). -/
theorem svcWord_w : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    IsaWitness.Std.SveV1.FetchHyp stP c acc := by
  obtain ⟨c, acc, sF, B⟩ := start_stP Rat
  have H := B.H
  rw [seeReset_stP] at H
  exact ⟨c, acc, ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep, H.hnoReset, H.hnoIllegal,
    H.syncCfg, H.nonSecure, H.hdataBacked⟩⟩
end Cycle

end IsaWitness.Release.Export.W1Seal
