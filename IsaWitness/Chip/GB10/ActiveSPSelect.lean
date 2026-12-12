/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.ActiveSPFault
public import IsaWitness.Chip.GB10.Ld1bBiSPInv
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.BtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Cycle
namespace IsaWitness.Chip.GB10.ActiveSP
set_option autoImplicit false
set_option maxRecDepth 16000
public section

theorem select_fault {s : State} (m b see z)
    (hr : s.regs = Ld1bBiSP.regsAt m b see z CntbRegistry.start.regs)
    (bad : spBad s.regs = true) (idle fetch : Prog) :
    ∃ t, (selectBase 31#5 true idle fetch).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.events = s.events ∧ ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
        AArch64_SPAlignmentFault () u = .error (.User (.Error_ExceptionTaken ())) t ∧
        ExceptionOutcomeFrom [] .alignment u t := by
  let a := bumpState 1352 s
  let ks := regime0Sites a.regs ++ [667]
  let u := skipState ks a
  have ur : u.regs = s.regs := BtiStep.bumpsState_regs ks a
  have hm := Ld1bBiSP.bumps_mem ks a
  obtain ⟨t, taken, receipt, ev⟩ := fault u (Ld1bBiSP.inv_setup m b see z (ur.trans hr) [])
  refine ⟨t,?_,ev.trans hm.2,u,ur,hm.1,hm.2,taken,receipt⟩
  change (spCheckProg fetch).run s = _
  rw [spCheckProg,Prog.run_bump,Prog.run_skip,Prog.run_test]
  have test : spBad u.regs = true := ur.symm ▸ bad
  simp only [show spBad (skipState (regime0Sites (bumpState 1352 s).regs ++ [667])
    (bumpState 1352 s)).regs = true from test, ite_true, Prog.run_call, Call.run, Exc.run]
  rw [taken]

end
end IsaWitness.Chip.GB10.ActiveSP
