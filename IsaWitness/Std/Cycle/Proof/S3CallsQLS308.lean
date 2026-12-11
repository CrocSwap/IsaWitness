module
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Forms.Sve.Cntd
import all IsaWitness.Std.Forms.Sve.Cntd.Defs
import all IsaWitness.Std.Forms.Sve.CountResult.Defs
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Kit.SveAccess.Program
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.EodCases

/-! Reasoned CensusSlow row (D213): `qx_Sve_Cntd` proves `CensusSlow.q_Sve_Cntd`. The census search times
out by re-walking `checkSVE` in every branch, so `checkSVE` is walked once,
for an arbitrary continuation and guard (`cntd_check`), and the count-result leaf is proved once (after modsys's
S3HeavyCntd; its `ControlClosed` instantiation does not apply here, since an exception call's argument clause needs
the guard facts of checkSVE's own tests). -/

open IsaWitness.Std.SimdControlFacts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

namespace IsaWitness.Std.Cycle.Proof.S3CallsQ
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

local macro "ca_gen" : tactic =>
  `(tactic| repeat' (first | ca_step | ca_call | ca_kont | (intro _) | split | contradiction | ca_delta))

private theorem cntd_finish (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    ∀ G, (SveCount.finish imm4 pattern rd).CallArgs ExcArgsOK G := by
  intro G; unfold SveCount.finish; ca_gen

private theorem cntd_eod (bti : Bool) {p : Prog} (h : ∀ G, p.CallArgs ExcArgsOK G) :
    ∀ G, (EodCases.eodW bti p).CallArgs ExcArgsOK G := by
  intro G; unfold EodCases.eodW
  cases bti
  · exact h G
  · simp only [↓reduceIte]; ca_gen

private theorem cntd_check {next : Prog} (h : ∀ G, next.CallArgs ExcArgsOK G) :
    ∀ G, (SveAccess.checkSVE next).CallArgs ExcArgsOK G := by
  intro G; unfold SveAccess.checkSVE
  repeat' (first | exact h _ | ca_step | ca_call | (intro _) | split | contradiction | ca_delta)

private theorem cntd_body (bti : Bool) (x : Forms.Sve.Cntd.Fields) :
    ∀ G, (Forms.Sve.Cntd.body bti x).CallArgs ExcArgsOK G := by
  intro G; unfold Forms.Sve.Cntd.body
  repeat' (first | exact cntd_eod bti (cntd_check (cntd_finish _ _ _)) _ | exact cntd_check (cntd_finish _ _ _) _ | ca_step | ca_call | ca_kont | (intro _) | split | contradiction | ca_delta)

private theorem c_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs ExcArgsOK (fun _ => True) := by
  intro c hc real _ (x : Forms.Sve.Cntd.Fields)
  simp only [Forms.Sve.Cntd.witness, Forms.Sve.Cntd.spec, EodCases.spec, EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · simp only [EodCases.caseB]
    repeat' (first | exact cntd_body _ _ _ | ca_step | ca_call | ca_kont | (intro _) | split | contradiction | ca_delta)

public section

/-- `CensusSlow.q_Sve_Cntd` (D213): the census proof lifted along `callArgs_partTakenQ`. -/
theorem qx_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs PartTakenQ (fun _ => True) :=
  fun c hc real _ x => callArgs_partTakenQ (c_Sve_Cntd c hc real x)

end
end IsaWitness.Std.Cycle.Proof.S3CallsQ
