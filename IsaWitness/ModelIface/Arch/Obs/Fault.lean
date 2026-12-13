/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Fault-record observation projection (v2.5)

An exception event carries the model's `FaultRecord`. Many producers start from an oracle-drawn
record
(DRAW-LEAK, census/draw-leak-summary.tsv: `domain`, `ipaddress`, `paddress`, `merrorstate`,
`debugmoe`, `extflag`,
`assuredonly`, `dirtybit`, `overlay`, `s1tagnotdata`, `tagaccess`, `toplevel` in about 50 functions,
and the embedded
`access` descriptor collapsed). The observation keeps the fields no producer leaves drawn
(`statuscode`, `write`,
`secondstage`, `s2fs1walk`, `gpcfs2walk`), and `level` for the translation-table walk faults
(Translation,
AccessFlag, Permission, AddressSize; `level` is drawn only by AArch32 PC alignment / software
breakpoint, external
aborts and the 64-byte load/store faults). This is the fault-outcome record wmm-1 consumes
(`s2fs1walk` is s1ptw).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Obs

omit hMF in
/-- The observable part of a fault record. -/
structure FaultObs where
  statuscode : Fault
  write : Bool
  secondstage : Bool
  s2fs1walk : Bool
  gpcfs2walk : Bool
  level : Option Int
  deriving BEq
omit hMF in
/-- The walk faults, whose `level` is the walk level. -/
def faultHasLevel : Fault → Bool
  | .Fault_Translation | .Fault_AccessFlag | .Fault_Permission | .Fault_AddressSize => true
  | _ => false

omit hMF in
def faultObs (f : FaultRecord) : FaultObs :=
  { statuscode := f.statuscode, write := f.write, secondstage := f.secondstage, s2fs1walk :=
      f.s2fs1walk,
    gpcfs2walk := f.gpcfs2walk, level := if faultHasLevel f.statuscode then some f.level else none }

end IsaWitness.Std.Obs
