/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Exception.Internal.Entry
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Read congruences of the five EntryQ field conditions (statement correction 2026-12-04): each
depends only on
fields that agree between the state the model reads it in and the state EntryQ.Reads names. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
drive_interface exl_native, exl_eq, exl_spec : fun (s : State) => GetCurrentEXLOCKEN () s
read_congr exl_congr : exl_spec
drive_interface nmi_native, nmi_eq, nmi_spec : fun (s : State) (el : BitVec 2) => nmiCond el s
read_congr nmi_congr : nmi_spec
drive_interface pan_native, pan_eq, pan_spec : fun (s : State) => panCond s
read_congr pan_congr : pan_spec
drive_interface nva_native, nva_eq, nva_spec : fun (s : State) (el : BitVec 2) => nvAdjCond el s
read_congr nva_congr : nva_spec
drive_interface lo32_native, lo32_eq, lo32_spec : fun (s : State) (el : BitVec 2) =>
    lowerUsing32 el s
read_congr lo32_congr : lo32_spec
end IsaWitness.Std.Exception
