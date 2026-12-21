/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.SeeScope

/-! # User Lane L5D (`#373`): `Register._Z` writes keep `InScope`, `Debug.Off`, `ifetchAcc` -/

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

namespace IsaWitness.ModelIface.Step.Export.UserZScope

write_keep ZKeep : Register._Z

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.EDSCR_read ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.EDECCR_read ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.CurrentSecurityState ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.CreateAccDescIFetch ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.BigEndian ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto
#prop_gen ArmFull.Functions.AlignmentEnforced ZKeep ZAuto by
  write_keep_inst_tac ZKeep ZAuto

theorem ifetchAcc_Z (s : State) (z : Vector (BitVec 2048) 32) :
    ifetchAcc (W Register._Z z s) = ifetchAcc s := by
  simpa only [ifetchAcc] using IsaWitness.Std.UserView.CycleAddress.runVal_write
    ((ZKeep.iff _).1 (ZAuto.ArmFull.Functions.CreateAccDescIFetch ())) z s

theorem alignmentEnforced_Z (s : State) (z : Vector (BitVec 2048) 32) :
    runVal (AlignmentEnforced ()) (W Register._Z z s) = runVal (AlignmentEnforced ()) s :=
  IsaWitness.Std.UserView.CycleAddress.runVal_write
    ((ZKeep.iff _).1 (ZAuto.ArmFull.Functions.AlignmentEnforced ())) z s

theorem bigEndian_Z (k : AccessType) (s : State) (z : Vector (BitVec 2048) 32) :
    runVal (BigEndian k) (W Register._Z z s) = runVal (BigEndian k) s :=
  IsaWitness.Std.UserView.CycleAddress.runVal_write
    ((ZKeep.iff _).1 (ZAuto.ArmFull.Functions.BigEndian k)) z s

theorem inScope_Z {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (z : Vector (BitVec 2048) 32)
    (hcfg : cfgAt (W Register._Z z s) va = cfgAt s va)
    (hs : InScope s va acc c) : InScope (W Register._Z z s) va acc c := by
  refine {
    cfg := hcfg.trans hs.cfg
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((ZKeep.iff _).1 (ZAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((ZKeep.iff _).1 (ZAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    noSPE := hs.noSPE
    debugQuiet := by
      rw [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((ZKeep.iff _).1 (ZAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((ZKeep.iff _).1 (ZAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _))]
      exact hs.debugQuiet
    descMem := hs.descMem }

private theorem answers_Z {α : Type} {f : SailM α} {s : State} {v : α}
    (z : Vector (BitVec 2048) 32) (hk : ZKeep f) (ha : Debug.Answers f s v) :
    Debug.Answers f (W Register._Z z s) v :=
  IsaWitness.Std.UserView.CycleAddress.answers_write ((ZKeep.iff f).1 hk) s z ha

theorem debugOff_Z {s : State} (z : Vector (BitVec 2048) 32) (h : Debug.Off s) :
    Debug.Off (W Register._Z z s) where
  mdscr := h.mdscr
  noHalt := {
    edscr := by
      obtain ⟨v, ha, h1, h2, h3⟩ := h.noHalt.edscr
      exact ⟨v, answers_Z z (ZAuto.ArmFull.Functions.EDSCR_read ()) ha, h1, h2, h3⟩
    edeccr := answers_Z z (ZAuto.ArmFull.Functions.EDECCR_read ()) h.noHalt.edeccr
    edecr := h.noHalt.edecr }
  speOff := answers_Z z (ZAuto.ArmFull.Functions.StatisticalProfilingEnabled ()) h.speOff
  speIdle := h.speIdle
  brbeOff := answers_Z z (ZAuto.ArmFull.Functions.BranchRecordAllowed s.regs.PSTATE.EL) h.brbeOff

end IsaWitness.ModelIface.Step.Export.UserZScope
end
