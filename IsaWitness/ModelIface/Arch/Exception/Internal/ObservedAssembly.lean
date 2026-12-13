/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.ObservedAssembly
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcValue
public import IsaWitness.ModelIface.Arch.Exception.Internal.PstateValues
public import IsaWitness.ModelIface.Arch.Exception.Internal.SpsrValues
public import IsaWitness.ModelIface.Arch.Exception.Internal.EsrTrace
public import IsaWitness.ModelIface.Arch.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Exception.Internal.MemTags

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1-obs assembly: `TakeExceptionObserved sub` from the per-clause receipts, given the footprint
clause
(`FootprintRestore sub`, the one obligation not yet proved). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open IsaWitness.Std.Kit.Tools.NoReturn in
source_no_return takeException_noRet : fun (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) => AArch64_TakeException el rec ret off

theorem takeException_observed_of_footprint (sub : SubFootprints) (hfp : FootprintRestore sub) :
    TakeExceptionObserved sub := by
  intro el rec ret off s hc hq
  refine ⟨takeException_noRet el rec ret off s, fun e t h =>
      ⟨takeException_onlyTaken el rec ret off s hc hq e t h, ?_⟩⟩
  obtain ⟨q, hr⟩ := takeException_reads' el rec ret off s hc hq e t h
  obtain ⟨zero, mid, -, hsp⟩ := takeException_spsr_receipt el rec ret off s t e hc hq h q hr
  have hps := takeException_pstate_receipt el rec ret off s t e hc hq h q hr
  have hr0 := hr
  obtain ⟨-, -, -, -, -, -, -, -, helr, -⟩ := takeException_trace el rec ret off s hc hq e t h
  obtain ⟨-, -, -, -, -, -, -, -, hvbar, hnv2, hec, hpcq, -, hlo, -, -, -⟩ := hr
  obtain ⟨pc, hpcq', hpc⟩ := takeException_pc el rec ret off s hc hq e t h q hvbar hlo
  have hpq : pc = q.pc := queryD_unique _ _ _ _ hpcq' hpcq
  have hmt := takeException_memTags el rec ret off s
  rw [h] at hmt
  simp only [Kit.Core.ObservationFrame.stateOf, memTags, Prod.mk.injEq] at hmt
  refine ⟨q, ⟨zero, 0, 0⟩, hr0, helr, hsp _ rfl, hps, hpc.trans hpq,
    fun hrep => takeException_esr el rec ret off s hc hq q hnv2 (hec hrep) hrep e t h,
    hfp el rec ret off s hc hq e t h, hmt.1, by simp⟩

end IsaWitness.Std.Exception
