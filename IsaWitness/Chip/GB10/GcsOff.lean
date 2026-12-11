/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GcsEnRes0
public import IsaWitness.Std.Arch.Exception.Internal.A64Tail

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Under `Gb10ScrGcsEnRes0`, `GCSEnabled` answers false below EL3 without changing the state: GB10 implements EL3
(`gb10_core_l1_features`) and SCR_EL3.GCSEn is 0. So the GCS SYS forms (`GCSPOPM`, `GCSSS1`, `GCSSS2`) end the
instruction before their `GCSDataCheckException`. In AArch64 state (`PSTATE.nRW = 0`). -/
theorem gcsEnabled_gb10_off (el : BitVec 2) (s : State) (m : MatchesChipFull gb10 s.regs)
    (gcsEn : Gb10ScrGcsEnRes0 s) (aa64 : s.regs.PSTATE.nRW = 0#1) (below : el ≠ EL3) : GCSEnabled el s = .ok false s := by
  obtain ⟨a64el0, -, -, a64el3, a32el0, -⟩ := gb10_core_l1_features m
  have h2 := (gb10_core_l1_features m).2.2.1
  have below' : (el != EL3) = true := by simpa using below
  have gcsEn' : _get_SCR_EL3_Type_GCSEn (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1 :=
    (gb10ScrGcsEnRes0_iff s).1 gcsEn
  have h5 : (s.regs.PSTATE.nRW == 1#1) = false := by rw [aa64]; decide
  simp [GCSEnabled, UsingAArch32, HaveAArch32, HaveAArch64, IsaWitness.Std.Regime.haveEL_run,
      IsaWitness.Std.Regime.haveEL, bind, EStateM.bind, readReg, PreSail.readReg, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert, isFeatureImplemented_run,
      a64el0, a64el3, a32el0, h2, h5, below', gcsEn']


end IsaWitness.Chip.GB10
end
