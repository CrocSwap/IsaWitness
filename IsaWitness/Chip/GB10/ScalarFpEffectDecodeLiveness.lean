/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME

import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private def FpControlScope (r : Regs) : Prop :=
  Debug.UserCtx { (default : State) with regs := r } ∧ haltedAt r = false ∧
  CatchQuiet { (default : State) with regs := r } ∧ ThisInstrA64 r ∧ MatchesChipFull gb10 r

private theorem fpScope_fpsr (r : Regs) (value : BitVec 64) (scope : FpControlScope r) :
    FpControlScope {r with FPSR := value} := by
  obtain ⟨user, halted, quiet, encoding, matched⟩ := scope
  obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := user
  exact ⟨⟨el0, a64, no32, security, aa64el0, pmu⟩, halted, quiet,
    thisInstrA64_iff.2 ((thisInstrA64_iff (r := r)).1 encoding), matched⟩

private theorem gb10_fpExceptionEdges : FpExceptionEdges FpControlScope := by
  refine (fpExceptionEdges_iff FpControlScope).2 ⟨fpScope_fpsr, ?_⟩
  intro except ctrl s cfg scope
  obtain ⟨user, halted, quiet, encoding, matched⟩ := scope
  obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := user
  exact gb10_fpProcessException_noME except ctrl s cfg
    ⟨el0, a64, no32, security, aa64el0, pmu⟩ halted quiet encoding matched

private theorem fpScope_atPrefix {form : Form} (s : State)
    (ready : UserReady form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    FpControlScope (Register.SEE.set form.seeIndex s.regs) := by
  have quiet := catchQuiet_of_off s s debug ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
  exact ⟨⟨el0, a64, no32, security, aa64el0, pmu⟩, haltedAt_of_off debug, quiet,
    thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding), matched⟩


theorem gb10_fabs_noME {real : Type} [SailReal real] (x : Fabs.Fields) (s : State)
    (ready : UserReady Fabs.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fabs.encode x)) s :=
  fabs_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches [4107] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [4107] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fneg_noME {real : Type} [SailReal real] (x : Fneg.Fields) (s : State)
    (ready : UserReady Fneg.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fneg.encode x)) s :=
  fneg_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches [4109] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [4109] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fcmp_noME {real : Type} [SailReal real] (x : Fcmp.Fields) (s : State)
    (ready : UserReady Fcmp.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcmp.encode x)) s :=
  fcmp_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fcmpe_noME {real : Type} [SailReal real] (x : Fcmpe.Fields) (s : State)
    (ready : UserReady Fcmpe.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcmpe.encode x)) s :=
  fcmpe_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fccmp_noME {real : Type} [SailReal real] (x : Fccmp.Fields) (s : State)
    (ready : UserReady Fccmp.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fccmp.encode x)) s :=
  fccmp_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fcvtzs_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzs.Fields) (s : State)
    (ready : UserReady Fcvtzs.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcvtzs.encode x)) s :=
  fcvtzs_noME x s ready debug
    (gb10_fpAccessEdge_atPrefix Fcvtzs.sites s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches Fcvtzs.sites s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fcvtzu_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzu.Fields) (s : State)
    (ready : UserReady Fcvtzu.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcvtzu.encode x)) s :=
  fcvtzu_noME x s ready debug
    (gb10_fpAccessEdge_atPrefix Fcvtzu.sites s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches Fcvtzu.sites s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)



theorem gb10_fadd_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fadd.Fields) (s : State) (ready : UserReady Fadd.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fadd.encode x)) s :=
  fadd_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fsub_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fsub.Fields) (s : State) (ready : UserReady Fsub.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fsub.encode x)) s :=
  fsub_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fmul_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fmul.Fields) (s : State) (ready : UserReady Fmul.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fmul.encode x)) s :=
  fmul_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fdiv_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fdiv.Fields) (s : State) (ready : UserReady Fdiv.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fdiv.encode x)) s :=
  fdiv_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fmadd_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fmadd.Fields) (s : State) (ready : UserReady Fmadd.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fmadd.encode x)) s :=
  fmadd_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_fcvt_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fcvt.Fields) (s : State) (ready : UserReady Fcvt.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcvt.encode x)) s :=
  fcvt_noME x s ready debug
    (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_scvtf_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Scvtf.Fields) (s : State) (ready : UserReady Scvtf.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Scvtf.encode x)) s :=
  scvtf_noME x s ready debug
    (gb10_fpAccessEdge_atPrefix Scvtf.sites s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches Scvtf.sites s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


theorem gb10_ucvtf_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Ucvtf.Fields) (s : State) (ready : UserReady Ucvtf.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Ucvtf.encode x)) s :=
  ucvtf_noME x s ready debug
    (gb10_fpAccessEdge_atPrefix Ucvtf.sites s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches Ucvtf.sites s ready debug encoding matched)
    gb10_fpExceptionEdges (fpScope_atPrefix s ready debug encoding matched)


end IsaWitness.Chip.GB10
end
