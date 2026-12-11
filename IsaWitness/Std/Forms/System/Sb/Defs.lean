/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.Core.Defs
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.UserView.EffectsAuto

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System
namespace Sb

abbrev form : Form := .«sb_aarch64_instrs_system_barriers_sb»
abbrev Fields := Unit

def encode (_ : Fields) : BitVec 32 := 0xd50330ff#32

def exec : BtiStep.ExecSpec Unit :=
  FeatureProgram.wrap .FEAT_SB (System.callBody (fun _ => .barrier (.Barrier_SB ())))

noncomputable def body : Unit → SailM Unit :=
  FeatureProgram.body .FEAT_SB execute_aarch64_instrs_system_barriers_sb

end Sb
end IsaWitness.Std.Forms.System
end
