/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMoveNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem gb10_fmov_noME {real : Type} [SailReal real] (x : Fmov.Fields) (s : State)
    (ready : UserReady Fmov.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fmov.encode x)) s :=
  fmov_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches [4108] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [4108] s ready debug encoding matched)


theorem gb10_fmovImm_noME {real : Type} [SailReal real] (x : FmovImm.Fields) (s : State)
    (ready : UserReady FmovImm.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (FmovImm.encode x)) s :=
  fmovImm_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)


theorem gb10_fcsel_noME {real : Type} [SailReal real] (x : Fcsel.Fields) (s : State)
    (ready : UserReady Fcsel.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcsel.encode x)) s :=
  fcsel_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)


theorem gb10_fmovGen_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : FmovGen.Fields) (s : State)
    (ready : UserReady FmovGen.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (FmovGen.encode x)) s :=
  fmovGen_noME x s ready debug
    (gb10_fpAccessEdge_atPrefix FmovGen.sites s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches FmovGen.sites s ready debug encoding matched)


end IsaWitness.Chip.GB10
end
