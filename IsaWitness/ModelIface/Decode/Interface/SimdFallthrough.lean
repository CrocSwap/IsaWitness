/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

/-! [F] (D1009) SIMD decode fall-through facts for the 5 AdvSIMD SEE raisers whose `immh = 0`
words have no allocated modified-immediate encoding above their SEE index. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.SimdFallthrough

class Facts : Prop where
  decode_fcvtzuVector : ∀ {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (s : State), word &&& 0xbff8fc00#32 = 0x2f00fc00#32 → 341 ≤ Register.SEE.get s.regs →
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s
  decode_rshrn : ∀ {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (s : State), word &&& 0xbff8fc00#32 = 0x0f008c00#32 → 744 ≤ Register.SEE.get s.regs →
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s
  decode_sqrshrnVector : ∀ {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (s : State), word &&& 0xbff8fc00#32 = 0x0f009c00#32 → 920 ≤ Register.SEE.get s.regs →
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s
  decode_uqrshrnVector : ∀ {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (s : State), word &&& 0xbff8fc00#32 = 0x2f009c00#32 → 924 ≤ Register.SEE.get s.regs →
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s
  decode_sqrshrunVector : ∀ {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (s : State), word &&& 0xbff8fc00#32 = 0x2f008c00#32 → 928 ≤ Register.SEE.get s.regs →
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s

end IsaWitness.ModelIface.Decode.SimdFallthrough
