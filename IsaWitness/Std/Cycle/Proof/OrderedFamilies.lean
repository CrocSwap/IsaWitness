/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ExclusiveFaultOrder
public import IsaWitness.Std.Forms.LoadStore.Ordered.Bundle
import all IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Ordered.Defs
import all IsaWitness.Std.Kit.LoadStore.Writeback.Defs
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Base.Schema.Defs

import all IsaWitness.Std.Kit.LoadStore.OrderedUnscaled.Defs
import all IsaWitness.Std.Kit.LoadStore.OrderedWB.Defs
import all IsaWitness.Std.Kit.LoadStore.WbDecode.Defs
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Base.Draw
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit.OrderedUnscaled IsaWitness.Std.LdstKit.OrderedWB
open IsaWitness.Std.Forms.LoadStore.Ordered
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace ProfileOrder

theorem acqLoad (sz reg : Nat) (lo : Bool) (rn rt : BitVec 5) :
    ProfileOrder (orderedLoadProg sz reg lo rn rt) := by
  unfold orderedLoadProg
  cases lo <;> exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))))

theorem speOk (ar ex at' : BitVec 1) (load : Bool) :
    ProfileOrder (speExtendedTail ar ex at' load) :=
  test (call (fun _ h => h) fun _ => done) done

theorem relStore (sz : Nat) (lo : Bool) (rn rt : BitVec 5) (off : Int) :
    ProfileOrder (orderedStoreProg sz lo rn rt off) := by
  unfold orderedStoreProg
  cases lo <;> exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    peek fun _ => call (fun _ h => h) fun _ => speOk _ _ _ _)))

theorem rcLoad (sz reg : Nat) (rn rt : BitVec 5) :
    ProfileOrder (rcpcLoadProg sz reg rn rt) := by
  unfold rcpcLoadProg
  exact bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))

theorem unscaledLoad (sz reg : Nat) (sg : Bool) (rn rt : BitVec 5) (off : BitVec 64) :
    ProfileOrder (ldapurLoadProg sz reg sg rn rt off) := by
  have ht : speTail.Returns := by
    intro s
    unfold speTail
    rw [Prog.run_test]
    split <;> exact ⟨_, rfl⟩
  unfold ldapurLoadProg
  exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write ht)))

theorem unscaledStore (sz : Nat) (rn rt : BitVec 5) (off : BitVec 64) :
    ProfileOrder (stlurStoreProg sz rn rt off) := by
  have ht : ProfileOrder speTail := test (write fun s => ⟨s, rfl⟩) done
  unfold stlurStoreProg
  exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    peek fun _ => call (fun _ h => h) fun _ => ht)))


theorem retBase (rn : BitVec 5) (a : BitVec 64) {p : Prog} (h : p.Returns) :
    (setBase rn a p).Returns := by
  unfold setBase
  split <;> intro s <;> first | exact h _ | (unfold setSP; rw [Prog.run_setRegs]; exact h _) | (unfold setX; rw [Prog.run_setRegs]; exact h _)

theorem rcTail (rn : BitVec 5) (wb unk : Bool) (a : BitVec 64) :
    (rcpcWbTail rn wb unk a).Returns := by
  unfold rcpcWbTail
  dsimp only
  split
  · split
    · intro s
      obtain ⟨v, hv⟩ := undef_pure (.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))) trivial
        (nextLabel 6 s) (bumpState 6 s)
      rw [Prog.run_choose, hv]
      exact retBase _ _ (speReturns _ _ _ _) _
    · exact retBase _ _ (speReturns _ _ _ _)
  · exact speReturns _ _ _ _

theorem rcWb (sz reg off : Nat) (rn rt : BitVec 5) (wb unk : Bool) :
    ProfileOrder (rcpcLoadWBProg sz reg off rn rt wb unk) := by
  unfold rcpcLoadWBProg
  exact bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (rcTail _ _ _ _))

theorem storeWb (sz : Nat) (off : Int) (rn rt : BitVec 5) (unk : Bool) :
    ProfileOrder (orderedStoreWBProg sz off rn rt unk) := by
  have post (addr : BitVec 64) : ProfileOrder (setBase rn addr (speExtendedTail 1#1 0#1 0#1 false)) := by
    unfold setBase
    split <;> exact write (speReturns _ _ _ _)
  unfold orderedStoreWBProg
  refine bump (bump (bump (descriptor _ fun _ => base rn fun _ => ?_)))
  dsimp only
  split
  · exact choice fun _ => call (fun _ h => h) fun _ => post _
  · exact peek fun _ => call (fun _ h => h) fun _ => post _

theorem overlapLoad (b ov : Bool) {k : Bool → Bool → Prog}
    (h : ∀ w u, ProfileOrder (k w u)) : ProfileOrder (wbOverlapLD b ov k) := by
  unfold wbOverlapLD
  split
  · apply choice
    intro v
    split
    · exact eod b fail
    · exact eod b fail
    · exact eod b (h _ _)
    · exact eod b (h _ _)
  · exact eod b (h _ _)

theorem overlapStore (b ov : Bool) {k : Bool → Prog}
    (h : ∀ u, ProfileOrder (k u)) : ProfileOrder (wbOverlapST b ov k) := by
  unfold wbOverlapST
  split
  · apply choice
    intro v
    split
    · exact eod b (h _)
    · exact eod b fail
    · exact eod b fail
    · exact eod b (h _)
  · exact eod b (h _)

end ProfileOrder

private theorem censusLDAPR : ProfileFaultForm LDAPR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPR.execSpec LDAPR.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.rcLoad _ _ _ _

private theorem censusLDAPRB : ProfileFaultForm LDAPRB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPRB.execSpec LDAPRB.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.rcLoad _ _ _ _

private theorem censusLDAPRH : ProfileFaultForm LDAPRH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPRH.execSpec LDAPRH.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.rcLoad _ _ _ _

private theorem censusLDAPR_WB : ProfileFaultForm LDAPR_WB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases LDAPR_WB.prog LDAPR_WB.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.overlapLoad _ _ fun _ _ => ProfileOrder.rcWb _ _ _ _ _ _ _

private theorem censusLDAPUR : ProfileFaultForm LDAPUR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPUR.execSpec LDAPUR.form.seeIndex [4401, 4402, 4403] ?_⟩
  exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _

private theorem censusLDAPURB : ProfileFaultForm LDAPURB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPURB.execSpec LDAPURB.form.seeIndex [4404, 4405, 4406] ?_⟩
  exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _

private theorem censusLDAPURH : ProfileFaultForm LDAPURH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPURH.execSpec LDAPURH.form.seeIndex [4407, 4408, 4409] ?_⟩
  exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _

private theorem censusLDAPURSB : ProfileFaultForm LDAPURSB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPURSB.execSpec LDAPURSB.form.seeIndex [4410, 4411, 4412] ?_⟩
  exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _

private theorem censusLDAPURSH : ProfileFaultForm LDAPURSH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPURSH.execSpec LDAPURSH.form.seeIndex [4413, 4414, 4415] ?_⟩
  exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _

private theorem censusLDAPURSW : ProfileFaultForm LDAPURSW.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAPURSW.execSpec LDAPURSW.form.seeIndex [4416, 4417, 4418] ?_⟩
  exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _

private theorem censusLDAR : ProfileFaultForm LDAR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDAR.execSpec LDAR.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.acqLoad _ _ _ _ _

private theorem censusLDARB : ProfileFaultForm LDARB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDARB.execSpec LDARB.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.acqLoad _ _ _ _ _

private theorem censusLDARH : ProfileFaultForm LDARH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDARH.execSpec LDARH.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.acqLoad _ _ _ _ _

private theorem censusLDLAR : ProfileFaultForm LDLAR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDLAR.execSpec LDLAR.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.acqLoad _ _ _ _ _

private theorem censusLDLARB : ProfileFaultForm LDLARB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDLARB.execSpec LDLARB.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.acqLoad _ _ _ _ _

private theorem censusLDLARH : ProfileFaultForm LDLARH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases LDLARH.execSpec LDLARH.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.acqLoad _ _ _ _ _

private theorem censusSTLLR : ProfileFaultForm STLLR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLLR.execSpec STLLR.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.relStore _ _ _ _ _

private theorem censusSTLLRB : ProfileFaultForm STLLRB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLLRB.execSpec STLLRB.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.relStore _ _ _ _ _

private theorem censusSTLLRH : ProfileFaultForm STLLRH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLLRH.execSpec STLLRH.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.relStore _ _ _ _ _

private theorem censusSTLR : ProfileFaultForm STLR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLR.execSpec STLR.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.relStore _ _ _ _ _

private theorem censusSTLRB : ProfileFaultForm STLRB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLRB.execSpec STLRB.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.relStore _ _ _ _ _

private theorem censusSTLRH : ProfileFaultForm STLRH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLRH.execSpec STLRH.form.seeIndex [] ?_⟩
  exact fun _ => ProfileOrder.relStore _ _ _ _ _

private theorem censusSTLR_WB : ProfileFaultForm STLR_WB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.eodCases STLR_WB.prog STLR_WB.form.seeIndex [] ?_⟩
  exact fun _ _ => ProfileOrder.overlapStore _ _ fun _ => ProfileOrder.storeWb _ _ _ _ _

private theorem censusSTLUR : ProfileFaultForm STLUR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLUR.execSpec STLUR.form.seeIndex [4419, 4420, 4421] ?_⟩
  exact fun _ => ProfileOrder.unscaledStore _ _ _ _

private theorem censusSTLURB : ProfileFaultForm STLURB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLURB.execSpec STLURB.form.seeIndex [4422, 4423, 4424] ?_⟩
  exact fun _ => ProfileOrder.unscaledStore _ _ _ _

private theorem censusSTLURH : ProfileFaultForm STLURH.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    ProfileOrder.cases STLURH.execSpec STLURH.form.seeIndex [4425, 4426, 4427] ?_⟩
  exact fun _ => ProfileOrder.unscaledStore _ _ _ _

@[expose] noncomputable def formsOrdered : List Form :=
  [LDAPR.form,
   LDAPRB.form,
   LDAPRH.form,
   LDAPR_WB.form,
   LDAPUR.form,
   LDAPURB.form,
   LDAPURH.form,
   LDAPURSB.form,
   LDAPURSH.form,
   LDAPURSW.form,
   LDAR.form,
   LDARB.form,
   LDARH.form,
   LDLAR.form,
   LDLARB.form,
   LDLARH.form,
   STLLR.form,
   STLLRB.form,
   STLLRH.form,
   STLR.form,
   STLRB.form,
   STLRH.form,
   STLR_WB.form,
   STLUR.form,
   STLURB.form,
   STLURH.form]

theorem checkedOrdered : CheckedProfile formsOrdered := by
  refine CheckedProfile.cons LDAPR.witness rfl censusLDAPR ?_
  refine CheckedProfile.cons LDAPRB.witness rfl censusLDAPRB ?_
  refine CheckedProfile.cons LDAPRH.witness rfl censusLDAPRH ?_
  refine CheckedProfile.cons LDAPR_WB.witness rfl censusLDAPR_WB ?_
  refine CheckedProfile.cons LDAPUR.witness rfl censusLDAPUR ?_
  refine CheckedProfile.cons LDAPURB.witness rfl censusLDAPURB ?_
  refine CheckedProfile.cons LDAPURH.witness rfl censusLDAPURH ?_
  refine CheckedProfile.cons LDAPURSB.witness rfl censusLDAPURSB ?_
  refine CheckedProfile.cons LDAPURSH.witness rfl censusLDAPURSH ?_
  refine CheckedProfile.cons LDAPURSW.witness rfl censusLDAPURSW ?_
  refine CheckedProfile.cons LDAR.witness rfl censusLDAR ?_
  refine CheckedProfile.cons LDARB.witness rfl censusLDARB ?_
  refine CheckedProfile.cons LDARH.witness rfl censusLDARH ?_
  refine CheckedProfile.cons LDLAR.witness rfl censusLDLAR ?_
  refine CheckedProfile.cons LDLARB.witness rfl censusLDLARB ?_
  refine CheckedProfile.cons LDLARH.witness rfl censusLDLARH ?_
  refine CheckedProfile.cons STLLR.witness rfl censusSTLLR ?_
  refine CheckedProfile.cons STLLRB.witness rfl censusSTLLRB ?_
  refine CheckedProfile.cons STLLRH.witness rfl censusSTLLRH ?_
  refine CheckedProfile.cons STLR.witness rfl censusSTLR ?_
  refine CheckedProfile.cons STLRB.witness rfl censusSTLRB ?_
  refine CheckedProfile.cons STLRH.witness rfl censusSTLRH ?_
  refine CheckedProfile.cons STLR_WB.witness rfl censusSTLR_WB ?_
  refine CheckedProfile.cons STLUR.witness rfl censusSTLUR ?_
  refine CheckedProfile.cons STLURB.witness rfl censusSTLURB ?_
  refine CheckedProfile.cons STLURH.witness rfl censusSTLURH ?_
  exact CheckedProfile.nil

end
end IsaWitness.Std.Cycle.Proof
