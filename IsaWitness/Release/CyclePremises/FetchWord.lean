/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.CyclePremises.State
public import IsaWitness.ModelIface.Step.Export.SveV1.C
public import IsaWitness.ModelIface.Step.Export.S3Prefix
public import IsaWitness.ModelIface.Step.Export.S3ExecChain
public import IsaWitness.ModelIface.Step.Export.S3MemHelpers
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Arch.Export.SpePre
public import IsaWitness.ModelIface.Arch.Export.Pmu
public import IsaWitness.ModelIface.Arch.Export.NoUserFrames
public import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
/-! Proof that `Exception.SvcDecode.cycleA64Word (stW w) = some w` if the interrupt poll takes nothing. -/


@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace IsaWitness.Release.Export.CyclePremises

local instance : IsaWitness.ModelIface.Step.StepFacts := stepSupplier

/-- `fetchWord?` at `stW w` returns `some w`. -/
theorem stW_view (w : BitVec 32) :
    fetchWord? (stW w) (stW w).regs._PC = some w := by
  have len := IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
    config (memOf (stW w)) (accessOf request true) 0#64 (stW_noResidual w)
  obtain ⟨alt, halts⟩ := List.length_eq_one_iff.mp len
  have ha : alt ∈ (translate config (memOf (stW w)) (accessOf request true) 0#64).alts := by
    rw [halts]; exact List.mem_singleton_self alt
  obtain ⟨⟨a, g, p, hok⟩, hupd⟩ := stW_leafFetch w ha
  have hfw := IsaWitness.ModelIface.Arch.S3Fetch.Facts.fetchWord_readWordLE
    (stW w) (stW w).regs._PC config 0x20000 alt.update
    ((stW_cfgAt w 0#64).trans st_cfgAt0) (by rw [stW_regs, pcZero]; decide) ?_ ?_ ?_
  · rw [hupd] at hfw
    exact hfw.trans (congrArg some (stW_readWordLE w))
  · rw [← IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access (stW_hacc w)]
    change okResult (translate config (memOf (stW w)) (accessOf request true) 0#64) =
      some (0x20000, alt.update)
    unfold okResult
    rw [halts]
    rcases alt with ⟨o, u⟩
    simp only at hok ⊢
    subst o
    rfl
  · exact fun i hi => (stW_backed w (0x20000 + i) (by omega)).2
  · rw [hupd]
    exact fun i hi => (stW_backed w (0x20000 + i) (by omega)).1

/-- The poll for pending interrupts at the start of the cycle takes none. A computation for a given word. -/
noncomputable def pollSkips (w : BitVec 32) : Bool :=
  match cycleDraws (stW w) with
  | .ok req s => match TakePendingInterrupts req s with
    | .ok false _ => true
    | _ => false
  | _ => false

theorem stW_pollSkip {w : BitVec 32} (h : pollSkips w = true) : ∃ req u v, cycleDraws (stW w) = .ok req u ∧
    TakePendingInterrupts req u = .ok false v := by
  unfold pollSkips at h
  split at h
  · split at h
    · exact ⟨_, _, _, by assumption, by assumption⟩
    · cases h
  · cases h

/-- If the poll takes no interrupt, the cycle starting at `stW w` observes the A64 word `w`. -/
theorem stW_cycleA64Word {w : BitVec 32} (h : pollSkips w = true) :
    Exception.SvcDecode.cycleA64Word (stW w) = some w := by
  obtain ⟨req, u, v, draw, poll⟩ := stW_pollSkip h
  exact IsaWitness.Std.SveV1.observedOfPoll (stW_fetchHyp w) draw poll (by rw [stW_regs, pcZero]; decide) (stW_view w)

end IsaWitness.Release.Export.CyclePremises
