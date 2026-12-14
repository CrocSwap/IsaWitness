/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ErrorCensusCases
public import IsaWitness.Release.Export.L6SysAll

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6SysErrorCalls
open IsaWitness.Release.Export.L6Retry IsaWitness.Release.Export.L6SysCensusRest
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.L6.L5A IsaWitness.Cycle.Proof.L6.L5A

namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false
set_option maxRecDepth 8192
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- D1239, row 214. Every reached form has an exact or class-specific exit. -/
theorem fullCaseCensus (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) : CaseCensus real inv s := by
  intro f x dr w r d cs reach form args
  by_cases sys : d.form ∈ systemSys
  · exact exactToCase (systemSysActual start cfg reach form sys)
  exact errorCensusNonSys start reach form args sys

/-- The original two projection conclusions hold outside the three exceptional classes.
The register equality for undefined and unpredictable exits needs no class exclusion. -/
theorem fullCaseExact (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) (u : State) :
    let p := cs.prog real d.fields
    (∀ e, p.run r = .error (.User e) u → (IsUNDEFINED e || IsUNPREDICTABLE e) = true →
      ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u → u.regs.PSTATE.EL ≠ 0#2 →
      CycleEpilogueReady u ∧
      ((Boundary.cycleSvcWord s = none ∨ ((Boundary.entryEsr u).toNat >>> 26) % 64 ≠ 21) →
        ¬fpTrapExit u →
        (((Boundary.entryEsr u).toNat >>> 26) % 64 ≠ 0x24 ∨ d.form ∉ formsStructureLoads) →
        projRegs u = projRegs r)) := by
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have exits := fullCaseCensus start cfg f x dr w r d cs reach form args
  refine ⟨(exits u).1, fun bad nz => ?_⟩
  obtain ⟨ready, post⟩ := (exits u).2 bad nz
  refine ⟨ready, fun noSvc noFp noLane => ?_⟩
  rcases noSvc with none | ne
  · exact ((exits.ordinary u).2 bad nz).2 none noFp noLane
  rcases post with same | ⟨_, ec, _⟩ | ⟨_, fp, _⟩ | ⟨_, load, ec, _⟩
  · exact same
  · exact (ne ec).elim
  · exact (noFp fp).elim
  · exact (noLane.elim (fun h => h ec) (fun h => h load)).elim

end IsaWitness.Release.Export.L6Faults
