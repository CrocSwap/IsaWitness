/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.SimdReg
public import IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Std.Kit.VectorEnableModel
public import IsaWitness.Std.Kit.ReadyBtiStep

@[expose] public section

-- CORE: Length selection and SVE enablement consume only draw sites before the framed Z register update.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

namespace IsaWitness.Std.SimdReg

def writeV {n : Nat} (i : Fin 32) (value : Regs → BitVec n) : Prog :=
  let finish := askEnabled fun enabled => storeWith i (fun s => value s.regs) (fun r => if enabled then lengthAt r else 128)
  testRegs streaming (lengthSetup true finish) (lengthSetup false finish)

def lengthReads : List Loc :=
  [.bBitVec_64 .ZCR_EL1, .bBitVec_64 .ZCR_EL2, .bBitVec_64 .ZCR_EL3,
   .bInt .__max_implemented_sveveclen, .bInt .__max_implemented_smeveclen]

end IsaWitness.Std.SimdReg
