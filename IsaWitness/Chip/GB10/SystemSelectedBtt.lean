/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ClassifiedSystemDecodeBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SystemInstrBtt
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemInstrNoSee
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemSelectedBtt
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem systemResult_atSee {reads : List Loc} {action : SailM Unit}
    (uses : ActionRequires reads action)
    (independent : ∀ l ∈ reads, overlap l (.bInt .SEE) = false)
    (see : Int) (s : State) (clean : NoSee (action s))
    (kept : BttNotReset (stateOf (action s)).regs) :
    let t := { s with regs := Register.SEE.set see s.regs }
    NoSee (action t) ∧ BttNotReset (stateOf (action t)).regs :=
  Decode.systemResult_atSee uses independent see s clean kept

theorem btt_of_classifiedSystemDispatch {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (step : StepReady s)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (ordinary : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      NoSee (body x after) ∧ BttNotReset (stateOf (body x after)).regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.btt_of_classifiedSystemDispatch x s ready step dispatch taken ordinary

theorem gb10_sys_btt {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s :=
  Decode.sys_btt x s ready step (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10_sys_access_run x {s with regs := Register.SEE.set Sys.form.seeIndex s.regs} matched)

end IsaWitness.Chip.GB10
end
