/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.S3OorWitness
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityFrame
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.S3StoreCallsSat
set_option autoImplicit false
set_option maxRecDepth 100000 in
private theorem host : c0.regime = .Regime_EL20 := by
  have h := (cfgAt_facts (cfg_B 0 (by decide))).choose_spec.regime
  have r : runVal (TranslationRegime EL0) s0 = some .Regime_EL20 := by rfl
  exact Option.some.inj (h.symm.trans r)

open IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3ReadCrossSat
set_option maxRecDepth 100000 in
/-- An eight-byte store to a lower-half VA outside the configured address range. -/
public theorem gb10_store_abort_frame :
    ∃ t, (Mem.Call.write (B + BitVec.ofNat 64 0) 8 (dacc .AccessType_GPR false) 0x1234).run s0 =
      .error (.User (.Error_ExceptionTaken ())) t ∧ EventsPrefix s0 t ∧ dataVATraceV2 (eventDelta s0 t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  obtain ⟨t, ab, pref, trace, frame⟩ := store_quantity_frame (n := 8) s0_inv
    (witScope 0 (by decide) gprData false) host witStoreAcc s0_memory (by decide +kernel)
    (by decide) (by unfold inQuantity16; decide +kernel) (little _) 0x1234
    (.inr (reads_oor _ (oorAt 0 (by decide) gprData false _)))
    (faults_oor _ (oorAt 0 (by decide) gprData false _))
  exact ⟨t, ab, pref, trace, frame⟩

set_option maxRecDepth 100000 in
/-- The same fault for the corresponding eight-byte GPR load. -/
public theorem gb10_read_abort_frame :
    ∃ (a : AccessDescriptor) (t : State), DataLoadAcc a ∧
      (Mem.Call.read (B + BitVec.ofNat 64 0) 8 a).run s0 = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s0 t ∧ dataVATraceV2 (eventDelta s0 t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  obtain ⟨t, ab, pref, trace, frame⟩ := read_quantity_frame (n := 8) s0_inv
    (raccScope 0 (by decide)) host raccData s0_memory (by decide +kernel)
    (by decide) (by unfold inQuantity16; decide +kernel) raccNotOrdered
    (.inr (reads_oor _ (raccOor 0 (by decide) _)))
    (faults_oor _ (raccOor 0 (by decide) _))
  exact ⟨racc, t, raccData, ab, pref, trace, frame⟩
end IsaWitness.Chip.GB10.S3StoreCallsSat
