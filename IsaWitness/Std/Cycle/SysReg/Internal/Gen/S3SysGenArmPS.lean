module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section
/-- The five EL0-reachable `MSR (immediate)` PSTATE fields keep `ExecInvW W sX` up to `ExecW sX`: each arm is a PSTATE
read-modify-write whose changed fields lie in the S3 data locations. -/
theorem okT_cpsr_allowed {W : Footprint} {sX : State} (field : PSTATEField) (operand : BitVec 4)
    (hf : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr]) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (execute_aarch64_instrs_system_register_cpsr field operand) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
  · unfold execute_aarch64_instrs_system_register_cpsr
    repeat' sys_step

/-- `FEAT_SME` is off at every `ExecW` state (`ExecFrame` → `EntryLivenessConfig`). -/
theorem noSME_of_execW {sX s : State} (h : ExecW sX s) : featureAt s.regs .FEAT_SME = false := by
  have hf := h.2.1
  unfold ExecFrame CycleSynchronousEntryConfig Exception.EntryLivenessConfig at hf
  exact hf.1.1.2.2.2.1

/-- **Gap 11, `SysOp.writePState`.** At a call state `u` with `ExecInvW W sX u`, under the census clause (the field is
one of the five EL0 `MSR (immediate)` PSTATE fields, or `FEAT_SME` is implemented; the second disjunct is impossible
at an S3 state), the PSTATE write ends in the weak invariant: the `hCallT` shape of `prog_runOK_execInvT`
(`S3TerminalCall`, a terminal entry-read write). -/
theorem sys_writePState_runOK2 {W : Footprint} {sX u : State} (field : PSTATEField) (operand : BitVec 4)
    (hI : ExecInvW W sX u)
    (hQ : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true) :
    RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u) := by
  have hf : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] := by
    rcases hQ with h | h
    · exact h
    · rw [noSME_of_execW hI.1.1] at h; cases h
  exact okT_cpsr_allowed field operand hf u hI

end

end IsaWitness.Std.Cycle.Proof.SysGen

#print axioms IsaWitness.Std.Cycle.Proof.SysGen.sys_writePState_runOK2
