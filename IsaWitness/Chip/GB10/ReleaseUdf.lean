/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Decode.Forms.Internal.UdfNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System.Udf
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

theorem gb10_udf_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs)
    (extra : Extra {s with regs := Register.SEE.set form.seeIndex s.regs}) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  let undefined : SailM Unit := sailThrow (.Error_Undefined ())
  let enabled := featureAt s.regs .FEAT_BTI
  let instr := __DecodeA64 (real := real) s.regs._PC.toNat (encode x)
  have decoded : instr s = (EodCases.eodW enabled (.raise (fun _ => .Error_Undefined ()))).run after :=
    decode_eq enabled real x _ s ready rfl
  have split : EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => undefined) after =
      (EodCases.eodW enabled (.raise (fun _ => .Error_Undefined ()))).run after :=
    EodCases.eod_bind enabled undefined _ after rfl ready.aarch64 ready.aa64el0 rfl
  have dispatch : instr s = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => undefined) after :=
    decoded.trans split.symm
  have step := ((cycleExecReady_iff s).1 phase).1
  have afterReady : CycleExecReady after := cycleExecReady_see s form.seeIndex phase
  have ordinary := cycleDecodeOutcome_of_undefined
    (I := fun t => CycleExecReady t ∧ Extra t) (E := CycleEpilogueReady)
    (show undefined after = .error (.User (.Error_Undefined ())) after from rfl)
    ⟨afterReady, extra⟩
  exact ⟨(udf_decodeOutcomes (real := real) x s ready step.off).2 step.btt,
    gb10_cycleOutcome_of_bti_at (form := form) (sites := []) (encode := encode)
      (body := fun _ => undefined) x s step.off dispatch latch chip afterReady ordinary.2⟩

end IsaWitness.Chip.GB10
end
