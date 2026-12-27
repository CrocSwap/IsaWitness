/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpStop

/-! # User L2 (M9) FP lane iteration and effect lowering. -/

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects

namespace IsaWitness.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge

theorem FpStop.peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, FpStop (k v)) : FpStop (.peek f k) := by
  intro x s hs e t hr
  rw [run_peek_l2] at hr
  exact h _ hs hr

theorem FpStop.setDone {g : State → Regs → Regs} {fp : Footprint} :
    FpStop (.setRegs g fp .done) := by
  intro x s _ e t hr
  rw [run_setRegs_l2] at hr
  cases hr

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

theorem FpStop.writeV {n : Nat} (i : Fin 32) (v : Regs → BitVec n) :
    FpStop (Impl.SimdReg.writeV i v) := by
  open FpStop in
    exact control.test
      (lengthSetup control true (askEnabled control fun _ => choose (by trivial) fun _ => setDone))
      (lengthSetup control false (askEnabled control fun _ => choose (by trivial) fun _ => setDone))

theorem FpStop.finish (fmt : Format) (dst : Fin 32) (seed : BitVec 128) (v : BitVec fmt.bits) :
    FpStop (Forms.ScalarFP.finish fmt dst seed v) := IsaWitness.Release.Export.Access.FpStop.writeV _ _

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]
theorem FpOnly.lower {α : Type} {m : Effects α} (hm : FpOnly m)
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) : FpStop (m.lower k) := by
  induction m <;> simp only [FpOnly] at hm <;> rw [Effects.lower]
  case pure a => exact hk a
  case alternate next ih => exact IsaWitness.Release.Export.Access.FpStop.peek (fun v => ih v (hm v))
  case query q next ih =>
    have tail : ∀ v, FpStop ((next v).lower k) := fun v => ih v (hm v)
    cases q with
    | aarch32 => rw [ControlQuery.lower]; intro x s; exact tail false
    | streaming => rw [ControlQuery.lower]; intro x s; exact IsaWitness.Release.Export.Access.FpStop.peek tail
    | fullA64 => rw [ControlQuery.lower]; intro x s; exact askFullA64 IsaWitness.Release.Export.Access.FpStop.control tail
  case ufc next ih => exact IsaWitness.Release.Export.Access.FpStop.write setUfc_frames projRegsFP_setUfc (ih hm)
  case tinyRound b next ih =>
    split
    · exact IsaWitness.Release.Export.Access.FpStop.write setUfc_frames projRegsFP_setUfc (ih hm)
    · exact ih hm
  case bump site next ih => exact IsaWitness.Release.Export.Access.FpStop.control.bump (ih hm)
  case choose site gen pureDraw recorded next ih =>
    intro x s hs e t hr
    obtain ⟨v, hv⟩ := pureDraw (nextLabel site s) (bumpState site s)
    rw [run_choose_l2, EStateM.bind, hv] at hr
    exact ih v (hm v) (s := bumpState site s) (IsaWitness.Release.Export.Access.FpStop.bumped site hs) hr
  case fpException e fpcr next ih => exact IsaWitness.Release.Export.Access.FpStop.process e fpcr (ih hm)

variable {W : Footprint} {x : State}

end IsaWitness.Release.Export.Access
