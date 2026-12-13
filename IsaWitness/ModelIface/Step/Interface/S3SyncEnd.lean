/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S5
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3SyncEnd
set_option autoImplicit false

/-- [F] (D903): Step-layer epilogue and PMU-EDSCR facts for `Cycle.Proof.S3V2.{EarlyEnd,Retire}`. -/
class Facts : Prop where
  syncEnd_of_epilogueReady : ∀ (tE : State) (hEp : CycleEpilogueReady tE)
    (hNoIT : Register.ShouldAdvanceIT.get tE.regs = false)
    (hA64OrBranch : Register.__ThisInstrEnc.get tE.regs = .__A64 ∨
      Register.__BranchTaken.get tE.regs = true),
    ∃ t : State, SyncEnd tE t ∧ Register._EDSCR.get t.regs = Register._EDSCR.get tE.regs
  pmu_edscr : ∀ (ev : BitVec 16) (s : State) (v : Unit) (t : State),
    PMUEvent ev s = .ok v t → Register._EDSCR.get t.regs = Register._EDSCR.get s.regs
  edscrOk_of_off : ∀ (s : State) (h : Debug.Off s),
    (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))

end IsaWitness.ModelIface.Step.S3SyncEnd
