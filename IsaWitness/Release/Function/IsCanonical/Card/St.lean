/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Card.CardInv
public import IsaWitness.Release.Export.CallRule
public import IsaWitness.Release.Export.UserCallView
/-!
# `Release.Function.IsCanonical.Card.St`: the composition's state type (D2497)

`CardSt lb imgs = {s // CardInv lb imgs s}`, `cardStep`: `UserCycle real invF` on `.1`, `cardProj`:
`userCallView ∘ Subtype.val`. `blEntryW_lift`: a `BlEntryW` proved for `InstrCycle` at
`seeReset s.1` (`CallBlEntry.blEntryW_cycle`) is `BlEntryW` for `cardStep` at `s`.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.Card
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi IsaWitness.Release.Export.CallRule
open IsaWitness.Release.Export.UserCallView (userCallView)

section St
variable {real : Type} [SailReal real] [SailReal.Laws real]

/-- The composition's states: the card's cycle boundaries. -/
abbrev CardSt (R : MapRef) (lb : BitVec 64) (imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))) :
    Type :=
  {s : State // CardInv (real := real) R lb imgs s}

/-- The composition's step: one user cycle. -/
def cardStep {R : MapRef} {lb : BitVec 64} {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (a b : CardSt (real := real) R lb imgs) : Prop :=
  UserCycle real invF a.1 b.1

/-- The composition's view. -/
def cardProj {R : MapRef} {lb : BitVec 64} {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (a : CardSt (real := real) R lb imgs) : CallViewW :=
  userCallView a.1

theorem pc_seeReset (x : State) : (seeReset x).regs._PC = x.regs._PC := rfl

theorem sp_seeReset (x : State) : (seeReset x).regs.SP_EL0 = x.regs.SP_EL0 := rfl

/-- **`BlEntryW` lifts** from `InstrCycle` at `seeReset s.1` to `cardStep` at `s`. -/
theorem blEntryW_lift {R : MapRef} {lb : BitVec 64}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    {s : CardSt (real := real) R lb imgs} {σ : Type} {Resv : CallViewW → Nat → Prop} {target : VA}
    {C : CallContractW σ} {g : σ}
    (h : BlEntryW (InstrCycle real invF) userCallView Resv target C g (seeReset s.1)) :
    BlEntryW cardStep cardProj Resv target C g s :=
  fun u hsu hpc => by
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hsp⟩ := h u.1 hsu hpc
    have h2' : u.1.regs.gpr[30] = (seeReset s.1).regs._PC + 4 := h2
    have hsp' : u.1.regs.SP_EL0 = (seeReset s.1).regs.SP_EL0 := hsp
    rw [pc_seeReset] at h2'
    rw [sp_seeReset] at hsp'
    exact ⟨⟨h1, h2', h3, h4, h5⟩, hsp'⟩

end St

end IsaWitness.Release.Function.IsCanonical.Card
