/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.ObservedAssembly
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Build the widened entry receipt from the normalized segment and one footprint frame. -/
public theorem takeException_observed_of_segment_restore (sub : SubFootprints)
    (hfp : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
      EntryCtx el s → CatchQuiet s → ∀ (e : exception) (t : State),
      EntrySeg2 el rec ret off s e t →
      (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs) :
    TakeExceptionObserved sub := by
  intro el rec ret off s hc hq
  refine ⟨takeException_noRet el rec ret off s, ?_⟩
  intro e t h
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ := takeException_segment el rec ret off s t hc hq e h
  have path : EntrySeg2 el rec ret off s e w := ⟨s2, u, hr, hm, hs⟩
  refine ⟨takeException_onlyTaken_of_segment hq path, ?_⟩
  obtain ⟨q, reads⟩ := takeException_reads'_of_segment el rec ret off s hc hq e w path
  obtain ⟨zero, _, _, hsp⟩ := takeException_spsr_receipt_of_segment el rec ret off s w e hc hq path
      q reads
  have hps := takeException_pstate_receipt_of_segment el rec ret off s w e hc hq path q reads
  obtain ⟨-, -, -, -, -, -, -, -, helr, -⟩ := takeException_trace_of_segment el rec ret off s hq e w
      path
  have hreads := reads
  obtain ⟨-, -, -, -, -, -, -, -, hvbar, hnv2, hec, hpcq, -, hlo, -, -, -⟩ := hreads
  obtain ⟨pc, hpcq', hpc⟩ := takeException_pc_of_segment el rec ret off s hc hq e w path q hvbar hlo
  have hpq : pc = q.pc := queryD_unique _ _ _ _ hpcq' hpcq
  have hregs : t.regs = w.regs := congrArg Prod.fst same
  have hmt := takeException_memTags el rec ret off s
  rw [h] at hmt
  change (t.mem, t.tags) = (s.mem, s.tags) at hmt
  refine ⟨q, ⟨zero, 0, 0⟩, reads, ?_, ?_, ?_, ?_, ?_, ?_, congrArg Prod.fst hmt, congrArg Prod.snd
      hmt⟩
  · rw [hregs]; exact helr
  · rw [hregs]; exact hsp _ rfl
  · rw [hregs]; exact hps
  · rw [hregs]; exact hpc.trans hpq
  · intro hrep
    rw [hregs]
    exact takeException_esr_of_segment el rec ret off s hc hq q hnv2 (hec hrep) hrep e w path
  · rw [hregs]
    exact hfp el rec ret off s hc hq e w path

end IsaWitness.Std.Exception.Iesb
