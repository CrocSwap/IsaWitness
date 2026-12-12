/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3WriteV2Bridge
public import IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
local notation "PartTakenQV2" => (WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag)
local notation "CensusQV2" => (fun {α : Type} (u : State) (c : Call α) => NoDefectQ u c → PartTakenQV2 u c)

public theorem partTakenQ_writeV2 {α : Type} (u : State) (c : Call α)
    (h : PartTakenQ u c) : PartTakenQV2 u c := by
  cases c with
  | mem op => cases op <;> first | exact h | exact Stlur.old_write h
  | _ => exact h

public theorem censusOK2_writeV2 {f : Form} {w : FormWitness f} (h : PartTakenCensusOK2 CensusQ w) :
    PartTakenCensusOK2 CensusQV2 w :=
  ⟨h.1, h.2.1, h.2.2.1, fun real _ _ cs hc fields =>
    Prog.CallArgs.monoQD (P := CensusQV2) (fun u c hq nd => partTakenQ_writeV2 u c (hq nd))
      (h.2.2.2.1 real cs hc fields), h.2.2.2.2⟩

public theorem censusOK2_ofPartTakenQV2 {f : Form} {w : FormWitness f} (h : PartTakenCensusOK2 PartTakenQV2 w) :
    PartTakenCensusOK2 CensusQV2 w :=
  ⟨h.1, h.2.1, h.2.2.1, fun real _ _ cs hc fields =>
    Prog.CallArgs.monoQD (P := CensusQV2) (fun _ _ hq _ => hq)
      (h.2.2.2.1 real cs hc fields), h.2.2.2.2⟩
end IsaWitness.Std.Cycle.Proof
