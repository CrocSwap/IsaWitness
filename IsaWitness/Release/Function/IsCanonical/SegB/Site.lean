/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Mem3
public import IsaWitness.Release.Function.IsCanonical.SegB.StpW
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.StpOffHalf
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Site
/-!
# `Release.Function.IsCanonical.SegB.Site`: segment B's words, load programs and sites (I3b)

`words k = word (26 + k)`; the three loads' programs (`prog_28`, `prog_29`, `prog_33`, by `rfl`)
and `cases_ldrh`; `siteLd` (`Alloc.siteLd` with the register width apart, for `ldrh`); `Site`:
the per-step site facts (the three `stp`, the three loads, `bl` at step 9, registers else).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Export
open IsaWitness.Release.TwoRun.CalleeSummary
open Push (rdv rdv_eq ldVal)
set_option autoImplicit false

/-- The word at trace step `k`. -/
abbrev words (k : Nat) : BitVec 32 := word (26 + k)

theorem prog_28 : Forms.LoadStore.LdrhImmU.execSpec.prog x28 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 16 32 false 0#5 9#5 4#64 := rfl

theorem prog_29 : Forms.LoadStore.LdrImmU.execSpec.prog x29 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 10#5 10#5 3728#64 := rfl

theorem prog_33 : Forms.LoadStore.LdrImmU.execSpec.prog x33 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 10#5 1#5 0#64 := rfl

theorem cases_ldrh : ∃ ks, Forms.LoadStore.LdrhImmU.data.cases =
    BtiStep.cases Forms.LoadStore.LdrhImmU.execSpec Forms.LoadStore.LdrhImmU.form.seeIndex ks :=
  ⟨_, rfl⟩

/-- A single-load site with its value: `dsz`-bit data into a `regsz`-bit register. -/
def siteLd (k : Nat) (see : Int) (dsz regsz : Nat) (Rn : BitVec 5) (off : BitVec 64)
    (u : State) : Prop :=
  siteLoadUB (words k) see dsz Rn off u ∧
    loadBindsB (words k) see dsz regsz false Rn off (ldVal (dsz / 8) Rn off u) u

/-- **Segment B's sites**, per trace step. -/
def Site : Nat → State → Prop
  | 0 => Step.siteStpOffHalf (words 0) x26
  | 2 => siteLd 2 Forms.LoadStore.LdrhImmU.form.seeIndex 16 32 0#5 4#64
  | 3 => siteLd 3 Forms.LoadStore.LdrImmU.form.seeIndex 64 64 10#5 3728#64
  | 6 => siteStpOffW (words 6) x32
  | 7 => siteLd 7 Forms.LoadStore.LdrImmU.form.seeIndex 64 64 10#5 0#64
  | 8 => Step.siteStpOffHalf (words 8) x34
  | 9 => siteBl (words 9)
  | k => siteReg (words k)

end IsaWitness.Release.Function.IsCanonical.SegB
