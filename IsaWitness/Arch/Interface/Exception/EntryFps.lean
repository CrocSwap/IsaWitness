/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Exception.Defs.EntryFps); body
  verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Exception
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.ModelIface.Model

/-- `BRBEException` / `BranchTo`'s branch-record writes (with the cycle ambient). -/
def brbeFp : Footprint :=
  CycleAmbient ++ [.bVector_BitVec_64_64 .Records_INF,
   .bVector_BitVec_64_64 .Records_SRC, .bVector_BitVec_64_64 .Records_TGT, .bBitVec_32 .EDESR,
   .bInt .__last_cycle_count, .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt
       .__num_ctx_breakpoints]

/-- `SPEBranch`'s writes not already in `brbeFp`, and `Hint_Branch`'s `Branchtypetaken`. -/
def speSub : Footprint :=
  [.bBitVec_64 .SPESamplePreviousBranchAddress, .field .SPESampleCounter, .field .SPERecordData,
   .field .Branchtypetaken]


end IsaWitness.Std.Exception
