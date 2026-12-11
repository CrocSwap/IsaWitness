module
public import IsaWitness.Std.Cycle.Proof.S3DrawsAuto
import all IsaWitness.Std.Cycle.Proof.S3DrawsAuto
public import IsaWitness.Std.Forms.Sve.Cntd
import all IsaWitness.Std.Forms.Sve.Cntd.Defs
import all IsaWitness.Std.Forms.Sve.CountResult.Defs
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Kit.EodCases

open IsaWitness.Std.SimdControlFacts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Cycle.Proof.S3Draws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# Cleanup 2.2: `Sve_Cntd` draw safety (the last CensusSlow d/t field)

As for `s_Sve_Cntd` (S3HeavyCntd): `SveAccess.checkSVE_closed` instantiated at `Prog.DrawsSafe`, with the trap,
undefined and count-result leaves proved once by the census draw step.
-/

local macro "ds_gen" : tactic =>
  `(tactic| repeat' (first | assumption | ds_kont | ds_safe | ds_step | (intro _) | split | contradiction | ds_delta))

public section

private theorem cntd_dclosed : ControlClosed (fun p => p.DrawsSafe) := ⟨fun h k => ⟨h, k⟩, fun h => h⟩

private theorem cntd_dundef : (Prog.raise (fun _ => .Error_Undefined ())).DrawsSafe := trivial

private theorem cntd_denter (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    (SveAccess.enterTrap kind code target).DrawsSafe := by
  unfold SveAccess.enterTrap
  ds_gen

private theorem cntd_dfp (target : BitVec 2) : (SimdAccess.fpTrap target).DrawsSafe := by
  unfold SimdAccess.fpTrap
  ds_gen

private theorem cntd_dfinish (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    (SveCount.finish imm4 pattern rd).DrawsSafe := by
  have last : (GprResult.prog [1743] rd (SveCount.countValue imm4 pattern)).DrawsSafe := by
    unfold GprResult.prog
    ds_gen
  exact ⟨SimdControlFacts.lengthSetup cntd_dclosed true last, SimdControlFacts.lengthSetup cntd_dclosed false last⟩

private theorem cntd_deod (bti : Bool) {p : Prog} (h : p.DrawsSafe) : (EodCases.eodW bti p).DrawsSafe := by
  unfold EodCases.eodW
  cases bti
  · exact h
  · simp only [↓reduceIte]
    ds_gen

private theorem cntd_dbody (bti : Bool) (x : Forms.Sve.Cntd.Fields) : (Forms.Sve.Cntd.body bti x).DrawsSafe := by
  unfold Forms.Sve.Cntd.body
  exact ⟨cntd_deod bti (SveAccess.checkSVE_closed cntd_dclosed cntd_denter cntd_dfp cntd_dundef
    (cntd_dfinish _ _ _)), cntd_deod bti cntd_dundef⟩

theorem d_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).DrawsSafe := by
  intro c hc real _ (x : Forms.Sve.Cntd.Fields)
  simp only [Forms.Sve.Cntd.witness, Forms.Sve.Cntd.spec, EodCases.spec, EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · simp only [EodCases.caseB]
    repeat' (first | exact cntd_dbody _ _ | assumption | ds_kont | ds_safe | ds_step | (intro _) | split | contradiction | ds_delta)

end
end IsaWitness.Std.Cycle.Proof.S3Draws
