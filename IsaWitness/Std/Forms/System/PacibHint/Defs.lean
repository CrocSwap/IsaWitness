/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.PacAddHint
public import IsaWitness.Std.Base.Decode.FixedBits

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.LdstKit
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System.PacibHint
open IsaWitness.Std.Decode
open IsaWitness.Std.Forms.System.PacAddHint

abbrev form : Form := .«pacib_aarch64_instrs_integer_pac_pacib_hint»

structure Fields where
  link : BitVec 1
  second : BitVec 1

def encode (x : Fields) : BitVec 32 := 3489992#22 +++ x.link +++ 5#3 +++ x.second +++ 31#5

end IsaWitness.Std.Forms.System.PacibHint
end
