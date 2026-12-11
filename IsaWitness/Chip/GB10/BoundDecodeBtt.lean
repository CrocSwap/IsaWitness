/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseMemoryExecuteBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BoundDecodeBtt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Btt

namespace IsaWitness.Chip.GB10

public theorem boundProgram_btt {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (step : StepReady s) (p : Prog) (t : State)
    (program : __DecodeA64 (real := real) s.regs._PC.toNat word s = p.run t)
    {raw : SailM Unit}
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      raw {s with regs := Register.SEE.set form.seeIndex s.regs})
    (kept : BttKeep raw) (checked : NoME p.run t ∧ NoSee (p.run t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s :=
  Btt.boundProgram_btt word s step p t program dispatch kept checked

end IsaWitness.Chip.GB10
