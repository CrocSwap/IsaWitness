/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting

public section

/-! # LOAD/STORE decoder routing

The class-specific half of routing a LOAD/STORE word through the frozen decoder: the top-level
    selection
of `__DecodeA64_LoadStore` (op0 bit 27 set, bit 25
    clear), its split into eight segments and a terminal one,
and the normalisations the generated segment proofs need beyond the SIMD ones. Route tables, arms
    and
certificates are the class-agnostic ones of `Decode/SimdRouting`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.Std

/-- Bits 27 and 25 of the word. -/
@[expose] def topMask : BitVec 32 := 0x0A000000#32
/-- LOAD/STORE: bit 27 set, bit 25 clear. -/
@[expose] def topValue : BitVec 32 := 0x08000000#32

end IsaWitness.ModelIface.Decode.LdstRouting
