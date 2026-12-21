/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddress
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase
public import IsaWitness.Release.TwoRun.GprScopeDefs
public import IsaWitness.ModelIface.Step.Export.UserZScope
public import IsaWitness.ModelIface.Step.Export.UserResetFetch
public import IsaWitness.Release.TwoRun.CoreFrame

/-!
# `Release.TwoRun.GprScope`: general-register writes keep the fetch and debug queries

`gprAll` is the register file's general-register vector as one register. `write_keep` /
`#prop_gen` show that the debug, profiling, security, stage-1 and instruction-fetch queries never
read it, so a write to it keeps `ifetchAcc` (`ifetchAcc_gpr`), `InScope` (`inScope_gpr`, with
`cfgAt` kept) and `Debug.Off` (`debugOff_gpr`).

-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Release.TwoRun.GprScope

write_keep GprKeep : gprAll

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.EDSCR_read GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.EDECCR_read GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.CurrentSecurityState GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto
#prop_gen ArmFull.Functions.CreateAccDescIFetch GprKeep GprAuto by
  write_keep_inst_tac GprKeep GprAuto

theorem ifetchAcc_gpr (s : State) (g : Vector (BitVec 64) 31) :
    ifetchAcc (W gprAll g s) = ifetchAcc s := by
  simpa only [ifetchAcc] using IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase.runVal_write
    ((GprKeep.iff _).1 (GprAuto.ArmFull.Functions.CreateAccDescIFetch ())) g s

theorem inScope_gpr {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (g : Vector (BitVec 64) 31) (hcfg : cfgAt (W gprAll g s) va = cfgAt s va)
    (hs : InScope s va acc c) : InScope (W gprAll g s) va acc c := by
  refine {
    cfg := hcfg.trans hs.cfg
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := by
      simpa only [IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase.runVal_write
        ((GprKeep.iff _).1 (GprAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := by
      simpa only [IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase.runVal_write
        ((GprKeep.iff _).1 (GprAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    noSPE := hs.noSPE
    debugQuiet := by
      rw [IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase.runVal_write
        ((GprKeep.iff _).1 (GprAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase.runVal_write
        ((GprKeep.iff _).1 (GprAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _))]
      exact hs.debugQuiet
    descMem := hs.descMem }

private theorem answers_gpr {α : Type} {f : SailM α} {s : State} {v : α}
    (g : Vector (BitVec 64) 31) (hk : GprKeep f) (ha : Debug.Answers f s v) :
    Debug.Answers f (W gprAll g s) v :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddress.answers_write ((GprKeep.iff f).1 hk) s g ha

theorem debugOff_gpr {s : State} (g : Vector (BitVec 64) 31) (h : Debug.Off s) :
    Debug.Off (W gprAll g s) where
  mdscr := h.mdscr
  noHalt := {
    edscr := by
      obtain ⟨v, ha, h1, h2, h3⟩ := h.noHalt.edscr
      exact ⟨v, answers_gpr g (GprAuto.ArmFull.Functions.EDSCR_read ()) ha, h1, h2, h3⟩
    edeccr := answers_gpr g (GprAuto.ArmFull.Functions.EDECCR_read ()) h.noHalt.edeccr
    edecr := h.noHalt.edecr }
  speOff := answers_gpr g (GprAuto.ArmFull.Functions.StatisticalProfilingEnabled ()) h.speOff
  speIdle := h.speIdle
  brbeOff := answers_gpr g (GprAuto.ArmFull.Functions.BranchRecordAllowed s.regs.PSTATE.EL)
    h.brbeOff

end IsaWitness.Release.TwoRun.GprScope
end
