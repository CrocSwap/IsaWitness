/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Lanes.ReadTerminalDefs
public import IsaWitness.Release.Export.UserReadAlignProjection

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem IsaWitness.Std.Regime

open IsaWitness.Release.Instruction.Syndrome
namespace IsaWitness.Release.Instruction.Lanes
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]


theorem read_terminal {sX u : State} (h : ExecW sX u) {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false) (z : State) (hz : z.regs = u.regs) :
    DataAbortEntryWith (ReadTerminal u) z acc := by
  intro va fault before shape access rb
  obtain ⟨t, err, ep, proj⟩ := abort_projection_terminal h data z hz va fault before shape access rb
  have bregs := rb.trans hz
  have frame := h.2.1
  have not16 : u.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, v, lvl, kind, same, _, _, _, _, _, run, ht, hr, _⟩ :=
    hDA.dataAbort_take u before va fault h.1 frame.1.1 frame.1.2.1 frame.1.2.2 not16 bregs
      shape (by rw [access]; exact data)
  cases err.symm.trans run
  rw [bregs] at hr
  exact ⟨t, err, ep, proj, el, rec, entry, lvl, kind, same, ht, hr⟩

end IsaWitness.Release.Instruction.Lanes
