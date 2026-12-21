/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames

@[expose] public noncomputable section

/-! D853 OPEN: v10 `Arch.Exception.Internal.RdFrames.lo32_queryD` (statement
    verbatim). Its v10 proof
rests on `drive_interface lo32_native .. : lowerUsing32` + `read_congr lo32_congr`
(`Arch.Exception.Internal.FieldCongr`), which the landed port left out: the drive interface alone
runs past the 20 s probe cap. The receipt transport cites only this statement. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- `lowerUsing32 el` is a pure query of the entry configuration `cfg`. -/
class _root_.IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  lo32_queryD : ∀ (el : BitVec 2) (a s : State) (_hcfg : cfg a = cfg s) (v : Bool) (ta : State)
    (_h : lowerUsing32 el a = .ok v ta), QueryD (lowerUsing32 el) s v

end IsaWitness.Std.Exception
