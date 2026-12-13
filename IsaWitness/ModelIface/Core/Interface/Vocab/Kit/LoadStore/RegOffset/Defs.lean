/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.LoadStore.RegOffset.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.AddSubExtend (regValue extendSites)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
/-- Register-offset load: `X[m]` extended and shifted, then the access at `base + offset`. -/
@[expose]
def regLoadProg (dsz regsize : Nat) (signed : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh :
    Nat) : Prog :=
  .peek (rd64 Rm) fun v =>
    bumps extendSites (loadProg 4546 4547 dsz regsize signed Rn Rt (regValue ext sh v) false false
        false true)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
/-- Register-offset store. -/
@[expose]
def regStoreProg (dsz : Nat) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) : Prog :=
  .peek (rd64 Rm) fun v =>
    bumps extendSites (storeProg 4546 4547 dsz Rn Rt (regValue ext sh v) false false false false
        true)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
/-- The decode as a program: `ok` is `option<1>`; `ks` the decode's draws. -/
@[expose]
def regDecode (ok b : Bool) (ks : List Nat) (k : Prog) : Prog :=
  if ok then bumps ks (EodCases.eodW b k) else EodCases.eodW b undefProg
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
/-- The model's UNDEF branch. -/
@[expose]
def regUndefM : SailM Unit := do
  (__ArmCertEndOfDecode ())
  (sailThrow ((.Error_Undefined ())) : SailM Unit)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
/-- The model's end of decode then the execute. -/
@[expose]
def regOkM (m : SailM Unit) : SailM Unit := do
  (__ArmCertEndOfDecode ())
  m
end IsaWitness.Std.LdstKit
