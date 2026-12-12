/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteLandQ
import IsaWitness.Std.Cycle.Proof.S3WriteV2Bridge
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public theorem landByteQ_of_writeV2 {α : Type} {u : State} {c : Call α}
    (h : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) : LandByteQ u c := by
  cases c with
  | mem op => cases op <;> first | exact h | exact .inl h
  | _ => exact h

public theorem landByteQ_of_v3 {α : Type} {u : State} {c : Call α}
    (h : PartTakenQV3 u c) : LandByteQ u c := by
  cases c with
  | mem op => cases op <;> first | exact h | exact Or.imp Stlur.old_write id h
  | _ => exact h

public theorem censusEncQSve_of_v2 {α : Type} {u : State} {c : Call α}
    (h : CensusEncQV2 u c) : CensusEncQSve u c :=
  ⟨fun hN => landByteQ_of_writeV2 (h.1 hN), h.2⟩

public theorem censusEncQSve_of_v3 {α : Type} {u : State} {c : Call α}
    (h : CensusQV3 u c) (he : EncQ u c) : CensusEncQSve u c :=
  ⟨fun hN => landByteQ_of_v3 (h hN), he⟩

public theorem censusEncSve_of_v2 {inv : InventoryWitnesses}
    (h : PartTakenInventoryCensus2 @CensusEncQV2 inv) :
    PartTakenInventoryCensus2 @CensusEncQSve inv := by
  intro f w hw
  obtain ⟨fp, view, raises, args, ls⟩ := h f w hw
  refine ⟨fp, view, raises, ?_, ls⟩
  intro real _ _ cs hcs x
  exact Prog.CallArgs.monoQD (fun _ _ hc => censusEncQSve_of_v2 hc) (args real cs hcs x)

end IsaWitness.Std.Cycle.Proof
