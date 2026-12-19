/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public section
open IsaWitness.Std
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

def readCallKinds : List CallKind := [.read, .readP, .tagRead, .load64B, .gcsPop]

def writeCallKinds : List CallKind :=
  [.write, .writeP, .writePO, .tagWrite, .store64B, .store64BRet, .gcsPush]

def atomicCallKinds : List CallKind := [.atomic, .atomicRCW, .setExclusive, .exclusivePass]

def memCallKinds : List CallKind := readCallKinds ++ writeCallKinds ++ atomicCallKinds

end IsaWitness.Cycle.Proof.User.Faults
