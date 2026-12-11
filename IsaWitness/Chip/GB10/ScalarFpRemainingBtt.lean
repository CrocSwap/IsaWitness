/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ScalarFpDecodeBttSources
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRemainingBtt
import all IsaWitness.Std.UserView.Decode.Forms.Internal.VectorResultNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.FpAccessNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ProgramBtt
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ProgramBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMoveNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMoveNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpEffectNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpEffectNoME

public section

/-! Branch-state preservation for scalar floating-point comparison, conversion and general-register move decoders. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
open IsaWitness.Std.Regime IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

open IsaWitness.Std.UserView.Btt
variable {P : Regs → Prop}

theorem fcmp_btt {real : Type} [SailReal real] (x : Fcmp.Fields) (s : State)
    (ready : UserReady Fcmp.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcmp.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcmp.encode x)) s :=
  IsaWitness.Std.UserView.Decode.fcmp_btt x s ready step taken access edges scope

theorem fcmpe_btt {real : Type} [SailReal real] (x : Fcmpe.Fields) (s : State)
    (ready : UserReady Fcmpe.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcmpe.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcmpe.encode x)) s :=
  IsaWitness.Std.UserView.Decode.fcmpe_btt x s ready step taken access edges scope

theorem fccmp_btt {real : Type} [SailReal real] (x : Fccmp.Fields) (s : State)
    (ready : UserReady Fccmp.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fccmp.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fccmp.encode x)) s :=
  IsaWitness.Std.UserView.Decode.fccmp_btt x s ready step taken access edges scope

theorem fcvtzs_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzs.Fields) (s : State)
    (ready : UserReady Fcvtzs.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Fcvtzs.sites {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Fcvtzs.sites {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvtzs.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcvtzs.encode x)) s :=
  IsaWitness.Std.UserView.Decode.fcvtzs_btt x s ready step access taken edges scope

theorem fcvtzu_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzu.Fields) (s : State)
    (ready : UserReady Fcvtzu.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Fcvtzu.sites {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Fcvtzu.sites {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvtzu.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcvtzu.encode x)) s :=
  IsaWitness.Std.UserView.Decode.fcvtzu_btt x s ready step access taken edges scope

theorem fcvt_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvt.Fields) (s : State)
    (ready : UserReady Fcvt.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvt.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcvt.encode x)) s :=
  IsaWitness.Std.UserView.Decode.fcvt_btt x s ready step taken access edges scope

theorem scvtf_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Scvtf.Fields) (s : State)
    (ready : UserReady Scvtf.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Scvtf.sites {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Scvtf.sites {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Scvtf.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Scvtf.encode x)) s :=
  IsaWitness.Std.UserView.Decode.scvtf_btt x s ready step access taken edges scope

theorem ucvtf_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Ucvtf.Fields) (s : State)
    (ready : UserReady Ucvtf.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Ucvtf.sites {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Ucvtf.sites {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Ucvtf.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ucvtf.encode x)) s :=
  IsaWitness.Std.UserView.Decode.ucvtf_btt x s ready step access taken edges scope

theorem fmovGen_btt {real : Type} [SailReal real] [SailReal.Laws real]
    (x : FmovGen.Fields) (s : State) (ready : UserReady FmovGen.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState FmovGen.sites {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState FmovGen.sites {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (FmovGen.encode x)) s :=
  IsaWitness.Std.UserView.Decode.fmovGen_btt x s ready step access taken

end IsaWitness.Chip.GB10
end
