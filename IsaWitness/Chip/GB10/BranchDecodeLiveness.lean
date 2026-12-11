/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem gb10_b_noME {real : Type} [SailReal real] (x : BitVec 26) (s : State)
    (ready : UserReady B.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (B.encode x)) s :=
  b_noME x s ready off
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)


theorem gb10_bl_noME {real : Type} [SailReal real] (x : BitVec 26) (s : State)
    (ready : UserReady BL.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (BL.encode x)) s :=
  bl_noME x s ready off (gb10_no_gcs matched)
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)


theorem gb10_bcond_noME {real : Type} [SailReal real] (x : BCond.Fields) (s : State)
    (ready : UserReady BCond.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (BCond.encode x)) s :=
  bcond_noME x s ready off
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)


theorem gb10_cbz_noME {real : Type} [SailReal real] (x : CBZ.Fields) (s : State)
    (ready : UserReady CBZ.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (CBZ.encode x)) s :=
  cbz_noME x s ready off
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)


theorem gb10_ret_noME {real : Type} [SailReal real] (x : RET.Fields) (s : State)
    (ready : UserReady RET.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (RET.encode x)) s :=
  ret_noME x s ready off (gb10_no_gcs matched)
    (gb10_takenBtiEdge_of_matches [4009] s ready off encoding matched)


end IsaWitness.Chip.GB10
end
