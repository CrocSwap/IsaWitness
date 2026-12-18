/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Mem
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Site
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Mrs
/-! Per-word site predicates. The TLS read requires the fine-grained trap to be off.
The CBZ is a fall-through on the warm path. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Release.Export.LineCert
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
open Push (rdv rdv_eq ldVal)
set_option autoImplicit false

abbrev words := word

def siteLd (k : Nat) (see : Int) (dsz : Nat) (Rn : BitVec 5) (off : BitVec 64) (u : State) :
    Prop :=
  siteLoadUB (words k) see dsz Rn off u ∧
    loadBindsB (words k) see dsz dsz false Rn off (ldVal (dsz / 8) Rn off u) u

def Site : Nat → State → Prop
  | 0 => siteStpPre (words 0) x0
  | 1 => siteStoreUB (words 1) Forms.LoadStore.StrImmU.form.seeIndex 64 31#5 16#64
  | 3 => fun u => siteReg (words 3) u ∧ Step.FgtTpidrOff u.regs
  | 10 => fun u => siteLdpB (words 10) x10
      (rdv 8 u (KitLdpPost.baseVal 10#5 u.regs))
      (rdv 8 u (KitLdpPost.baseVal 10#5 u.regs + 8#64)) u
  | 13 => siteLd 13 Forms.LoadStore.LdrImmU.form.seeIndex 64 9#5 280#64
  | 14 => siteStoreUB (words 14) Forms.LoadStore.StrImmU.form.seeIndex 64 10#5 0#64
  | 15 => siteLd 15 Forms.LoadStore.LdrImmU.form.seeIndex 64 9#5 8#64
  | 17 => siteLd 17 Forms.LoadStore.LdrImmU.form.seeIndex 64 0#5 0#64
  | 18 => siteLd 18 Forms.LoadStore.LdrImmU.form.seeIndex 32 9#5 16#64
  | 19 => siteStoreUB (words 19) Forms.LoadStore.StrImmU.form.seeIndex 64 0#5 0#64
  | 20 => siteStoreUB (words 20) Forms.LoadStore.StrImmU.form.seeIndex 64 9#5 8#64
  | 22 => siteStoreUB (words 22) Forms.LoadStore.StrImmU.form.seeIndex 32 9#5 16#64
  | 23 => siteStoreUB (words 23) Forms.LoadStore.StrhImmU.form.seeIndex 16 0#5 4#64
  | 24 => siteLd 24 Forms.LoadStore.LdrImmU.form.seeIndex 64 31#5 16#64
  | 25 => fun u => siteLdpPost (words 25) x25
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) u
  | 26 => siteRet (words 26)
  | k => siteReg (words k)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
