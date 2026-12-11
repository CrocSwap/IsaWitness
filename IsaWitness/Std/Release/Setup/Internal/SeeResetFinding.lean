/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Schema
import all ArmFull.Fn.M1049
import all ArmFull.Fn.M1554
import all ArmFull

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.ModelDefect

set_option autoImplicit false
set_option Elab.async false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- The A64 decoder sends a valid shifted EOR to its fallback when the
latch still holds the preceding MOVZ's clause index. The checked T0
second-retirement receipt supplies the value 698 before the third
preamble. This finding retains the actual end-of-decode guard and
undefined error in the raw model. -/
theorem seeNotResetPerInstruction {real : Type} [SailReal real] (s : State)
    (retained : Register.SEE.get s.regs = 698) :
    (__DecodeA64 (real := real) s.regs._PC.toNat 0xca013408#32 : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  simp (config := {decide := true}) only [__DecodeA64, ↓reduceIte, EStateM.bind]
  simp (config := {decide := true}) only [__DecodeA64_DataProcReg, ↓reduceIte,
    pure, EStateM.pure, EStateM.bind, bind, PreSail.readReg_apply, retained]

/-- The raw route throws the undefined error when the real guard succeeds
unchanged. This is the negative control for the corrected boundary. -/
theorem retainedSeeAfterMovz_undefined {real : Type} [SailReal real] (s : State)
    (retained : Register.SEE.get s.regs = 698)
    (guard : __ArmCertEndOfDecode () s = .ok () s) :
    (__DecodeA64 (real := real) s.regs._PC.toNat 0xca013408#32 : SailM Unit) s =
      .error (.User (.Error_Undefined ())) s := by
  rw [seeNotResetPerInstruction s retained]
  simp only [EStateM.bind, guard]
  rfl


end IsaWitness.Std.ModelDefect
end
