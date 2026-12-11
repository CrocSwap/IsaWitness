module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
import all IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
public import IsaWitness.Std.Forms.Sve.Cntd
import all IsaWitness.Std.Forms.Sve.Cntd.Defs
import all IsaWitness.Std.Forms.Sve.CountResult.Defs
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Kit.EodCases

open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
namespace IsaWitness.Std.Cycle.Proof.S3SeeRaises
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# Cleanup 2.3: `Sve_Cntd` raises only SEE-free kinds

The census tactic times out on CNTD by re-walking `checkSVE` (SVE/SME access checks and traps) in every branch.
`SveAccess.checkSVE_closed` is parametric in a `ControlClosed` property, so it is instantiated here at
`Raises seeFreeKinds` with the trap, undefined and count-result leaves proved once.
-/

local macro "rk_gen" : tactic =>
  `(tactic| repeat' (first | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta))

public section

private theorem cntd_closed : ControlClosed (fun p => p.Raises seeFreeKinds) := ⟨Prog.Raises.test, Prog.Raises.bump⟩

private theorem cntd_undef : (Prog.raise (fun _ => .Error_Undefined ())).Raises seeFreeKinds := .raise fun _ => undefOK

private theorem cntd_enter (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    (SveAccess.enterTrap kind code target).Raises seeFreeKinds := by
  unfold SveAccess.enterTrap
  rk_gen

private theorem cntd_finish (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    (SveCount.finish imm4 pattern rd).Raises seeFreeKinds := by
  have last : (GprResult.prog [1743] rd (SveCount.countValue imm4 pattern)).Raises seeFreeKinds := by
    unfold GprResult.prog
    rk_gen
  exact .test (raises_lengthSetup true last) (raises_lengthSetup false last)

private theorem cntd_eod (bti : Bool) {p : Prog} (h : p.Raises seeFreeKinds) :
    (EodCases.eodW bti p).Raises seeFreeKinds := by
  unfold EodCases.eodW
  cases bti
  · exact h
  · simp only [↓reduceIte]
    rk_gen

private theorem cntd_body (bti : Bool) (x : Forms.Sve.Cntd.Fields) :
    (Forms.Sve.Cntd.body bti x).Raises seeFreeKinds := by
  unfold Forms.Sve.Cntd.body
  exact .test (cntd_eod bti (SveAccess.checkSVE_closed cntd_closed cntd_enter raises_fpTrap cntd_undef
    (cntd_finish _ _ _))) (cntd_eod bti cntd_undef)

theorem s_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real]
    [SailReal.Laws real] x, (c.prog real x).Raises seeFreeKinds := by
  intro c hc real _ _ (x : Forms.Sve.Cntd.Fields)
  simp only [Forms.Sve.Cntd.witness, Forms.Sve.Cntd.spec, EodCases.spec, EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · simp only [EodCases.caseB]
    repeat' (first | exact cntd_body _ _ | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

end
end IsaWitness.Std.Cycle.Proof.S3SeeRaises
