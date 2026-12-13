/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.ModelIface.Decode
open IsaWitness.Std


/-- Exact model dispatch at a concrete instruction word with arbitrary PC and state.
The ready guard permits the decoder's SEE update before the indexed call. -/
structure Binding (word : BitVec 32) (see : Int) (decoder : SailM Unit) : Prop where
  dispatch (real : Type) [SailReal real] (pc : Int) (s : State)
    (ready : (Register.SEE.get s.regs <b see) = true) :
    (__DecodeA64 pc word : SailM Unit) s =
      decoder { s with regs := Register.SEE.set see s.regs }

/-- Exact dispatch for forms whose decoded operation uses the model's real carrier. -/
structure RealBinding (word : BitVec 32) (see : Int)
    (decoder : (real : Type) → [SailReal real] → SailM Unit) : Prop where
  dispatch (real : Type) [SailReal real] (pc : Int) (s : State)
    (ready : (Register.SEE.get s.regs <b see) = true) :
    (__DecodeA64 pc word : SailM Unit) s =
      (decoder real) { s with regs := Register.SEE.set see s.regs }

/-- An overlapping decode branch is selected after skipping its earlier SEE test. -/
structure RangedBinding (word : BitVec 32) (earlier see : Int) (decoder : SailM Unit) : Prop where
  dispatch (real : Type) [SailReal real] (pc : Int) (s : State)
    (skipEarlier : (Register.SEE.get s.regs <b earlier) = false)
    (ready : (Register.SEE.get s.regs <b see) = true) :
    (__DecodeA64 pc word : SailM Unit) s =
      decoder { s with regs := Register.SEE.set see s.regs }

end IsaWitness.ModelIface.Decode
