/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Branch
public import IsaWitness.Release.Function.IsCanonical.Tail.Trajectory
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Site

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.Function.IsCanonical.Tail
open IsaWitness.Release.Export
open IsaWitness.Release.TwoRun.CalleeSummary
open Push (rdv rdv_eq ldVal)
set_option autoImplicit false

abbrev words (k : Nat) := word (idx k)

def x42 : BitVec 26 := 4#26
def x46 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1#1, 31#5, 20#5, 1#12, 0#1⟩
def x47 : Forms.Conditional.Csinc.Fields :=
  { sf := 0#1, Rm := 31#5, cond := 1#4, Rn := 31#5, Rd := 0#5 }
def x48 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 6#7, 19#5, 31#5, 20#5⟩
def x49 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 2#12, 31#5, 23#5⟩
def x50 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 4#7, 21#5, 31#5, 22#5⟩
def x51 : Forms.LoadStore.LdpPost.Fields := ⟨1#1, 8#7, 30#5, 31#5, 29#5⟩
def x52 : Forms.Branch.RET.Fields := ⟨30#5⟩

theorem enc_42 : Forms.Branch.B.encode x42 = word 42 := by decide +kernel
theorem enc_46 : Forms.AddSubImm.Subs.data.encode x46 = word 46 := by decide +kernel
theorem enc_47 : Forms.Conditional.Csinc.data.encode x47 = word 47 := by decide +kernel
theorem enc_48 : Forms.LoadStore.LdpOffset.encode x48 = word 48 := by decide +kernel
theorem enc_49 : Forms.LoadStore.LdrImmU.encode x49 = word 49 := by decide +kernel
theorem enc_50 : Forms.LoadStore.LdpOffset.encode x50 = word 50 := by decide +kernel
theorem enc_51 : Forms.LoadStore.LdpPost.data.encode x51 = word 51 := by decide +kernel
theorem enc_52 : Forms.Branch.RET.encode x52 = word 52 := by decide +kernel

theorem prog_49 : Forms.LoadStore.LdrImmU.execSpec.prog x49 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 31#5 23#5 16#64 := rfl

def siteLd (k : Nat) (see : Int) (dsz regsz : Nat) (Rn : BitVec 5) (off : BitVec 64)
    (u : State) : Prop :=
  siteLoadUB (words k) see dsz Rn off u ∧
    loadBindsB (words k) see dsz regsz false Rn off (ldVal (dsz / 8) Rn off u) u

def pair (k : Nat) (x : Forms.LoadStore.LdpOffset.Fields) (off : BitVec 64) (u : State) :
    Prop :=
  siteLdpB (words k) x (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + off))
    (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + off + 8#64)) u

def Site : Nat → State → Prop
  | 0 => Step.siteB (words 0)
  | 3 => pair 3 x48 48#64
  | 4 => siteLd 4 Forms.LoadStore.LdrImmU.form.seeIndex 64 64 31#5 16#64
  | 5 => pair 5 x50 32#64
  | 6 => fun u => siteLdpPost (words 6) x51
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) u
  | 7 => siteRet (words 7)
  | k => siteReg (words k)

end IsaWitness.Release.Function.IsCanonical.Tail
