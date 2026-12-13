/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs

@[expose] public section

/-! [F] (D726) The signed-immediate SIMD/FP addressing mode of v10
`Kit/LoadStore/SIMDFPImmediate/Defs`, verbatim: `VectorImmediateMode` and its four selectors
(definitions only, rule C7). The programs and models of that v10 module stay in Core.P. -/
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

inductive VectorImmediateMode where
  | unscaled | preIndexed | postIndexed

def VectorImmediateMode.addressing : VectorImmediateMode → VectorPairAddressing
  | .unscaled => .offset
  | .preIndexed => .preIndexed
  | .postIndexed => .postIndexed

def VectorImmediateMode.first : VectorImmediateMode → Nat
  | .unscaled => 4612
  | _ => 4460

def VectorImmediateMode.second : VectorImmediateMode → Nat
  | .unscaled => 4613
  | _ => 4461

def VectorImmediateMode.tag (mode : VectorImmediateMode) (rn : BitVec 5) : Bool :=
  mode.addressing.writeback || rn.toNat != 31

end IsaWitness.Std.LdstKit
