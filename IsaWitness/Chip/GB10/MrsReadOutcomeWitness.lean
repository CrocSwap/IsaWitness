/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsDefaultOutcome
public import IsaWitness.Chip.GB10.MrsUndefinedOutcome
import all IsaWitness.Chip.GB10.MrsDefaultOutcome
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadSelection
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsSelectorTable
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadDispatch
public import IsaWitness.Chip.GB10.ReleaseDischargeWitnessState
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadRowsCatalogue
import all IsaWitness.Std.UserView.Decode.SysReg.Defs.MrsReadRowsShard00
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Chip.GB10.VheWitness
public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

/-- An EL0 MRS HCR_EL2 on the matched VHE configuration exercises the real
decoder and MRS handler for every destination register. -/
theorem gb10_mrsHcr_vhe_outcome {real : Type} [SailReal real] (rt : BitVec 5) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode ⟨1,4,1,1,0,rt⟩)) (vheWitness (-1)) := by
  let x : Mrs.Fields := ⟨1,4,1,1,0,rt⟩
  have d := gb10_vhe_discharge_state (s := vheWitness (-1)) rfl
  have key : Mrs.selector x ∈ MrsRead.undefinedKeys := by
    rw [show Mrs.selector x = 0xe088#16 from (by decide : Mrs.selector ⟨1,4,1,1,0,0⟩ = 0xe088#16)]
    exact List.Mem.head _
  exact gb10_mrsUndefined_selected x _ key (d.form Mrs.form (by decide) (by intro k h; cases h))
    d.execution vheWitness_thisInstrA64 (gb10_vhe_state_inputs (s := vheWitness (-1)) rfl).1

/-- An unallocated S2_0_C2_C0_0 read takes the fallback with any destination register. -/
theorem gb10_mrsDefault_vhe_outcome {real : Type} [SailReal real] (rt : BitVec 5) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode ⟨0,0,2,0,0,rt⟩)) (vheWitness (-1)) := by
  let x : Mrs.Fields := ⟨0,0,2,0,0,rt⟩
  have key : MrsOrdinaryDefault x := by
    refine ⟨?_, rfl, Or.inr (by decide : 2#4 ≠ 0#4), (by decide : 2#4 ≠ 11#4), (by decide : 2#4 ≠ 15#4)⟩
    exact Option.isNone_iff_eq_none.mpr MrsDispatch.default_sample
  have d := gb10_vhe_discharge_state (s := vheWitness (-1)) rfl
  exact gb10_mrsOrdinaryDefault_selected x _ key (d.form Mrs.form (by decide) (by intro k h; cases h))
    d.execution vheWitness_thisInstrA64 (gb10_vhe_state_inputs (s := vheWitness (-1)) rfl).1

end IsaWitness.Chip.GB10
end
