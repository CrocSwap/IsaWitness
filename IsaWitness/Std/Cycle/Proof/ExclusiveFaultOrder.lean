/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ProfileFaultForm
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle
import all IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Defs.ExclPair
import all IsaWitness.Std.Kit.Memory.Defs.ExclStoreCU
import all IsaWitness.Std.Kit.Memory.Defs.Exclusive
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Ordered.Defs
import all IsaWitness.Std.Kit.LoadStore.Writeback.Defs
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Base.Schema.Defs

open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.LdstKit.ExclPair
open IsaWitness.Std.Forms.LoadStore.Exclusive
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace ProfileOrder

theorem descriptor (f : AccessDescriptor → Regs → AccessDescriptor) {k : AccessDescriptor → Prog}
    (h : ∀ a, ProfileOrder (k a)) : ProfileOrder (accDescProg f k) :=
  choice fun _ => skip (peek h)

theorem exBase (rn : BitVec 5) (unknown : Bool) {k : BitVec 64 → Prog}
    (h : ∀ a, ProfileOrder (k a)) : ProfileOrder (exclBaseProg rn unknown k) := by
  unfold exclBaseProg
  split
  · exact base rn h
  split
  · exact choice h
  · exact base rn h

theorem cu (site : Nat) (ov b : Bool) {k : Bool → Prog} (h : ∀ u, ProfileOrder (k u)) :
    ProfileOrder (cuStep site ov b k) := by
  unfold cuStep
  split
  · apply choice
    intro v
    split
    · exact eod b fail
    · exact eod b fail
    · apply h
  · exact h false

theorem exLoad (ar : Bool) (sz reg : Nat) (rn rt : BitVec 5) :
    ProfileOrder (exclLoadSingleProg ar sz reg rn rt) := by
  unfold exclLoadSingleProg accExLDSTProg
  exact bump (bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => call (fun _ h => h) fun _ => write (speReturns _ _ _ _)))

theorem exStoreTail (ar : Bool) (sz : Nat) (rs : BitVec 5) (acc : AccessDescriptor)
    (addr : BitVec 64) (d : BitVec sz) : ProfileOrder (exclStorePairTail ar sz rs acc addr d) := by
  unfold exclStorePairTail
  refine call (fun _ h => h) fun pass => ?_
  cases pass
  · exact test (call (fun _ h => h) fun _ => write (speReturns _ _ _ _)) (write (speReturns _ _ _ _))
  · exact call (fun _ h => h) fun _ => choice fun _ => write (speReturns _ _ _ _)

theorem exStore (ar : Bool) (sz : Nat) (un ut : Bool) (rn rs rt : BitVec 5) :
    ProfileOrder (exclStoreSingleProg ar sz un ut rn rs rt) := by
  unfold exclStoreSingleProg accExLDSTProg
  apply bump
  apply bump
  apply descriptor
  intro acc
  apply exBase
  intro addr
  cases ut
  · exact peek fun d => exStoreTail ar sz rs acc addr d
  · exact choice fun d => exStoreTail ar sz rs acc addr d

theorem exPair (ar : Bool) (el sz : Nat) (un ut : Bool) (rn rs rt rt2 : BitVec 5) :
    ProfileOrder (exclStorePairProg ar el sz un ut rn rs rt rt2) := by
  unfold exclStorePairProg accExLDSTProg
  apply bump
  apply bump
  apply descriptor
  intro acc
  apply exBase
  intro addr
  split
  · exact choice fun d => exStoreTail ar sz rs acc addr d
  · exact peek fun _ => peek fun _ => bump (skip (peek fun _ => exStoreTail ar sz rs acc addr _))

theorem exStoreDecode (b ar : Bool) (sz : Nat) (rn rs rt : BitVec 5) :
    ProfileOrder (exclStoreCUProg b ar sz rn rs rt) :=
  cu _ _ _ fun _ => cu _ _ _ fun _ => eod b (exStore _ _ _ _ _ _ _)

theorem exPairDecode (b ar : Bool) (el : Nat) (rn rs rt rt2 : BitVec 5) :
    ProfileOrder (exclStorePairCUProg b ar el rn rs rt rt2) :=
  cu _ _ _ fun _ => cu _ _ _ fun _ => eod b (exPair _ _ _ _ _ _ _ _ _)

end ProfileOrder

private theorem censusLDXR : ProfileFaultForm LDXR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDXR.execSpec LDXR.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.exLoad _ _ _ _ _

private theorem censusLDXRB : ProfileFaultForm LDXRB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDXRB.execSpec LDXRB.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.exLoad _ _ _ _ _

private theorem censusLDXRH : ProfileFaultForm LDXRH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDXRH.execSpec LDXRH.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.exLoad _ _ _ _ _

private theorem censusLDAXR : ProfileFaultForm LDAXR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAXR.execSpec LDAXR.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.exLoad _ _ _ _ _

private theorem censusLDAXRB : ProfileFaultForm LDAXRB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAXRB.execSpec LDAXRB.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.exLoad _ _ _ _ _

private theorem censusLDAXRH : ProfileFaultForm LDAXRH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAXRH.execSpec LDAXRH.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.exLoad _ _ _ _ _

private theorem censusSTXR : ProfileFaultForm STXR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STXR.prog STXR.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _

private theorem censusSTXRB : ProfileFaultForm STXRB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STXRB.prog STXRB.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _

private theorem censusSTXRH : ProfileFaultForm STXRH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STXRH.prog STXRH.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _

private theorem censusSTLXR : ProfileFaultForm STLXR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STLXR.prog STLXR.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _

private theorem censusSTLXRB : ProfileFaultForm STLXRB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STLXRB.prog STLXRB.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _

private theorem censusSTLXRH : ProfileFaultForm STLXRH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STLXRH.prog STLXRH.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _

private theorem censusSTXP : ProfileFaultForm STXP.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STXP.prog STXP.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exPairDecode _ _ _ _ _ _ _

private theorem censusSTLXP : ProfileFaultForm STLXP.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STLXP.prog STLXP.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.exPairDecode _ _ _ _ _ _ _

@[expose] noncomputable def formsExclusive : List Form :=
  [LDXR.form,
   LDXRB.form,
   LDXRH.form,
   LDAXR.form,
   LDAXRB.form,
   LDAXRH.form,
   STXR.form,
   STXRB.form,
   STXRH.form,
   STLXR.form,
   STLXRB.form,
   STLXRH.form,
   STXP.form,
   STLXP.form]

theorem checkedExclusive : CheckedProfile formsExclusive := by
  refine CheckedProfile.cons LDXR.witness rfl censusLDXR ?_
  refine CheckedProfile.cons LDXRB.witness rfl censusLDXRB ?_
  refine CheckedProfile.cons LDXRH.witness rfl censusLDXRH ?_
  refine CheckedProfile.cons LDAXR.witness rfl censusLDAXR ?_
  refine CheckedProfile.cons LDAXRB.witness rfl censusLDAXRB ?_
  refine CheckedProfile.cons LDAXRH.witness rfl censusLDAXRH ?_
  refine CheckedProfile.cons STXR.witness rfl censusSTXR ?_
  refine CheckedProfile.cons STXRB.witness rfl censusSTXRB ?_
  refine CheckedProfile.cons STXRH.witness rfl censusSTXRH ?_
  refine CheckedProfile.cons STLXR.witness rfl censusSTLXR ?_
  refine CheckedProfile.cons STLXRB.witness rfl censusSTLXRB ?_
  refine CheckedProfile.cons STLXRH.witness rfl censusSTLXRH ?_
  refine CheckedProfile.cons STXP.witness rfl censusSTXP ?_
  refine CheckedProfile.cons STLXP.witness rfl censusSTLXP ?_
  exact CheckedProfile.nil

end
end IsaWitness.Std.Cycle.Proof
