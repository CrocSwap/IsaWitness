/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.StpOffHalf
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Site

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.Function.IsCanonical.RC
open IsaWitness.Release.Export
open IsaWitness.Release.TwoRun.CalleeSummary
open Push (rdv rdv_eq ldVal)
set_option autoImplicit false

abbrev words (k : Nat) : BitVec 32 := word (36 + k)

def x36 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 0#12, 19#5, 8#5⟩
def x37 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 0#5, 0#6, 31#5, 20#5⟩
def x38 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨0#1, 9#5, 8#5, 1#12, 0#1⟩
def x39 : Forms.Branch.BCond.Fields := ⟨4#19, 1#4⟩
def x40 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 19#5, 0#6, 31#5, 0#5⟩
def x41 : BitVec 26 := 0x41b92#26

theorem enc_36 : Forms.LoadStore.LdrImmU.encode x36 = word 36 := by decide +kernel
theorem enc_37 : Forms.LogicalShift.Orr.data.encode x37 = word 37 := by decide +kernel
theorem enc_38 : Forms.AddSubImm.Subs.data.encode x38 = word 38 := by decide +kernel
theorem enc_39 : Forms.Branch.BCond.encode x39 = word 39 := by decide +kernel
theorem enc_40 : Forms.LogicalShift.Orr.data.encode x40 = word 40 := by decide +kernel
theorem enc_41 : Forms.Branch.BL.encode x41 = word 41 := by decide +kernel

theorem prog_36 : Forms.LoadStore.LdrImmU.execSpec.prog x36 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 32 32 false 19#5 8#5 0#64 := rfl

def siteLd (k : Nat) (see : Int) (dsz regsz : Nat) (Rn : BitVec 5) (off : BitVec 64)
    (u : State) : Prop :=
  siteLoadUB (words k) see dsz Rn off u ∧
    loadBindsB (words k) see dsz regsz false Rn off (ldVal (dsz / 8) Rn off u) u

def Site : Nat → State → Prop
  | 0 => siteLd 0 Forms.LoadStore.LdrImmU.form.seeIndex 32 32 19#5 0#64
  | 3 => Step.siteBcond (words 3)
  | 5 => siteBl (words 5)
  | k => siteReg (words k)

end IsaWitness.Release.Function.IsCanonical.RC
