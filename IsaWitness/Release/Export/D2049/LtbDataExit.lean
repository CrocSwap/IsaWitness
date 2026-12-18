/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.LtbDataArm
public import IsaWitness.Release.Export.LdpMissing
/-! D2479. Card word zero fetches successfully. Its LDP cannot read X1 + 8.
The real cycle leaves EL0. Classification of the exit belongs to the card. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.LtbDataExit
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.LtbData IsaWitness.Release.Export.LtbDataArm
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The host regime and the TGE route hold together at this cycle start. -/
theorem host :
    (∀ x c, cfgAt stS x = some c → c.regime = .Regime_EL20) ∧
    _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get stS.regs) = 1#1 := by
  refine ⟨?_, by decide +kernel⟩
  intro x c hc
  rcases IsaWitness.ModelIface.Arch.L3A.Chain.halves stS x with h | h <;> rw [h] at hc
  all_goals
    have he := congrArg (Option.map Cfg.regime) hc
    exact Option.some.inj (he.symm.trans (by rfl))

theorem missing : el0ReadByte? stS 0x100008#64 = none := by
  unfold el0ReadByte?
  rw [LtbData.mem]
  decide +kernel

theorem fetch : fetchWord? stS stS.regs._PC = some 0xa940ac28#32 := by
  rw [← hwP]
  exact fetchWord_of_code codeP

theorem abortRun (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF t : State),
      Start real L6Retry.fullInventory stS c acc 0xa940ac28#32 sF ∧
      (__TopLevel (real := real) () : SailM Unit) stS = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨c, acc, sF, B⟩ := startP real
  obtain ⟨t, run, ne⟩ := LdpMissing.exitOfMissing B seeReset_stS (by rw [pc]; decide)
    readDescDisjoint host.1 btype fetch (by decide +kernel) clsP fieldsP
    (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide +kernel)
    (by change (el0ReadByte? stS 0x100008#64).isSome = false; rw [missing]; rfl)
  exact ⟨c, acc, sF, t, B, run, ne⟩

end IsaWitness.Release.Export.LtbDataExit
