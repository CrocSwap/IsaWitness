/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseIndirectBranch
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BranchBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Chip.GB10.ReleaseDirectBranch
import all IsaWitness.Chip.GB10.ReleaseIndirectBranch
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Forms.Branch.BCond
import all IsaWitness.Std.Forms.Branch.CBZ
import all IsaWitness.Std.Forms.Branch.RET

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch IsaWitness.Std.SimdAccess
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem gb10_b_btt {real : Type} [SailReal real] (x : BitVec 26) (s : State)
    (ready : UserReady B.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (B.encode x)) s :=
  b_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off latch chip) security

theorem gb10_bcond_btt {real : Type} [SailReal real] (x : BCond.Fields) (s : State)
    (ready : UserReady BCond.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BCond.encode x)) s :=
  bcond_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off latch chip) security

theorem gb10_cbz_btt {real : Type} [SailReal real] (x : CBZ.Fields) (s : State)
    (ready : UserReady CBZ.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CBZ.encode x)) s :=
  cbz_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off latch chip) security

theorem gb10_cbnz_btt {real : Type} [SailReal real] (x : CBNZ.Fields) (s : State)
    (ready : UserReady CBNZ.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CBNZ.encode x)) s :=
  cbnz_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off latch chip) security

theorem gb10_tbz_btt {real : Type} [SailReal real] (x : TBZ.Fields) (s : State)
    (ready : UserReady TBZ.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (TBZ.encode x)) s :=
  tbz_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off latch chip) security

theorem gb10_tbnz_btt {real : Type} [SailReal real] (x : TBNZ.Fields) (s : State)
    (ready : UserReady TBNZ.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (TBNZ.encode x)) s :=
  tbnz_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off latch chip) security

theorem gb10_bl_btt {real : Type} [SailReal real] (x : BitVec 26) (s : State)
    (ready : UserReady BL.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BL.encode x)) s :=
  bl_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off latch chip) security (gb10_no_gcs chip)

theorem gb10_br_btt {real : Type} [SailReal real] (x : BR.Fields) (s : State)
    (ready : UserReady BR.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BR.encode x)) s :=
  br_btt x s ready step
    (gb10_takenBtiEdge_of_matches [4007] s ready step.off latch chip) security

theorem gb10_blr_btt {real : Type} [SailReal real] (x : BLR.Fields) (s : State)
    (ready : UserReady BLR.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BLR.encode x)) s :=
  blr_btt x s ready step
    (gb10_takenBtiEdge_of_matches [4005] s ready step.off latch chip) security (gb10_no_gcs chip)

theorem gb10_ret_btt {real : Type} [SailReal real] (x : RET.Fields) (s : State)
    (ready : UserReady RET.form s) (step : StepReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (RET.encode x)) s :=
  ret_btt x s ready step
    (gb10_takenBtiEdge_of_matches [4009] s ready step.off latch chip) security (gb10_no_gcs chip)

end IsaWitness.Chip.GB10
end
