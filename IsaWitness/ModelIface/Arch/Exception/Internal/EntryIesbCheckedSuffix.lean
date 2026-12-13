/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbCheckedPrefix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

/-- Normalize the observed AArch64 entry tail after the mode check and the
optional IESB synchronization. -/
public theorem takeException_segment_of_tail (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s t : State)
    (a64 : s.regs.PSTATE.nRW = 0#1) (hq : CatchQuiet s) (e : exception)
    (tail : ∃ (sync : Bool) (s2 : State), s2.regs = s.regs ∧
      takeTail el rec ret off sync s2 = .error (.User e) t) :
    ∃ s2 u w : State, s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      seg2 el rec ret off false false u = .error (.User e) w ∧ rmte t = rmte w := by
  obtain ⟨sync, s2, hr, ht⟩ := tail
  have hn : s2.regs.PSTATE.nRW = 0#1 := hr ▸ a64
  rw [takeTail_unfold] at ht
  rcases usingAArch32_nrw0 s2 hn with hA64 | ⟨msg, err⟩
  · simp only [bind, EStateM.bind, hA64, pure, EStateM.pure, Bool.false_eq_true, ite_false] at ht
    rcases hm : MaybeZeroSVEUppers el s2 with ⟨⟨⟩, u⟩ | ⟨err, u⟩ <;> rw [hm] at ht
    · have ho := mz_osec el s2
      rw [hm] at ho
      change osec u = osec s2 at ho
      have hqU : CatchQuiet u := by
        change (osec u).extractLsb' 0 32 = 0#32
        rw [ho]
        simpa only [CatchQuiet, osec, hr] using hq
      obtain ⟨w, hw, htw⟩ := seg2_normalize_sync el rec ret off sync u t e hqU ht
      exact ⟨s2, u, w, hr, hm, hw, htw⟩
    · cases ht
      exact absurd hm (mz_noUser el s2 _ _)
  · simp only [bind, EStateM.bind, err] at ht
    cases ht

end IsaWitness.Std.Exception.Iesb
