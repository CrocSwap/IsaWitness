/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.SvebLdp

/-!
# `Release.Export.KitLoadU`: unsigned-offset single loads, one instruction (Doug D1999; kit L3.1)

Every form whose cases are `BtiStep.cases E see ks` with `E.prog x = loadUProg dsz regsz sg Rn Rt
off` (LDR X/W, LDRB, LDRH, LDRSB, LDRSH, LDRSW, unsigned offset; `ModelIface/Decode/FormsStep/
LoadStoreSingleKit`), with base `Rn ≠ SP`: after the decode prefix (`SEE`, the site bumps) and the
branch-target check, ONE read of `dbytes dsz` bytes at `X[Rn] + off` through `accGPR0 LOAD`, then
`Rt` gets `loadVal dsz regsz sg` of the bytes (`writeX64`, so `Rt = 31` discards) and the SPE tail
(`loadRegs`). As `SvebLdpStep.ldp_instr`, generic in the form: the read call's outcome and the
value binding `P` are hypotheses (`hreach`), stated at every reachable pre-execute state.
-/

@[expose] public noncomputable section
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Export.KitLoad
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false
variable {F : Type}

theorem bumps_run (ks : List Nat) (s : State) : ∃ s',
    (∀ p, (IsaWitness.Forms.Impl.BtiStep.bumps ks p).run s = p.run s') ∧ s'.regs = s.regs ∧
      s'.mem = s.mem := by
  induction ks generalizing s with
  | nil => exact ⟨s, fun _ => rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨s1, h1, r1, m1⟩ := run_bump k s
    obtain ⟨s2, h2, r2, m2⟩ := ih s1
    refine ⟨s2, fun p => ?_, r2.trans r1, m2.trans m1⟩
    simp only [IsaWitness.Forms.Impl.BtiStep.bumps, List.foldr]
    rw [h1]
    exact h2 p

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end IsaWitness.Release.Export.KitLoad
end
