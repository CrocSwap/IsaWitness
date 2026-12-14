/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Reads
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
import IsaWitness.Forms.LoadStore.Data2
import IsaWitness.Forms.LoadStore.Data3
import IsaWitness.Forms.LoadStore.Data4
import IsaWitness.Forms.LoadStore.Data6

set_option autoImplicit false
namespace IsaWitness.Forms.Table.ReadsLdst
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl IsaWitness.Forms.Kit.Reads

private theorem ldst_bti : ∀ l ∈ BtiStep.btiReads, l ∈ LdstKit.ldstReads := list_sub_of_all rfl
private theorem ar_bti : ∀ l ∈ BtiStep.btiReads, l ∈ LdstKit.AtomicReads.ldstReads :=
  list_sub_of_all rfl
private theorem ls64_bti : ∀ l ∈ BtiStep.btiReads, l ∈ LdstKit.ls64Reads := list_sub_of_all rfl
private theorem lso_bti : ∀ l ∈ BtiStep.btiReads, l ∈ LdstKit.lsoReads := list_sub_of_all rfl
private theorem ldst_feat : Loc.field RField.FeatureImpl ∈ LdstKit.ldstReads := by decide
private theorem ar_feat : Loc.field RField.FeatureImpl ∈ LdstKit.AtomicReads.ldstReads := by decide
private theorem ls64_feat : Loc.field RField.FeatureImpl ∈ LdstKit.ls64Reads := by decide
private theorem lso_feat : Loc.field RField.FeatureImpl ∈ LdstKit.lsoReads := by decide

rd_side ldst_bti
rd_side ar_bti
rd_side ls64_bti
rd_side lso_bti
rd_side ldst_feat
rd_side ar_feat
rd_side ls64_feat
rd_side lso_feat

rd_rule EodCases.eodW EodCases.eodW_reads
rd_rule BtiStep.bumps BtiStep.bumps_reads
rd_rule BtiStep.decodePrefix BtiStep.prefix_reads
rd_rule LdstKit.MemFeatureGate.featGuardProg LdstKit.MemFeatureGate.featGuardProg_reads
rd_rule LdstKit.MemFeatureGate.lseBumpEodProg LdstKit.MemFeatureGate.lseBumpEodProg_reads
rd_rule LdstKit.Atomic128.lse128DecodeProg LdstKit.Atomic128.lse128DecodeProg_reads
rd_rule LdstKit.Atomic128.atomic128Prog LdstKit.Atomic128.atomic128Prog_reads
rd_rule LdstKit.ExclPairLoad.exclLoadPairProg LdstKit.ExclPairLoad.exclLoadPairProg_reads
rd_rule LdstKit.ExclPairLoad.exclLoadPairCUProg LdstKit.ExclPairLoad.exclLoadPairCUProg_reads
rd_rule LdstKit.OrderedUnscaled.ldapurLoadProg LdstKit.OrderedUnscaled.ldapurLoadProg_reads
rd_rule LdstKit.OrderedUnscaled.stlurStoreProg LdstKit.OrderedUnscaled.stlurStoreProg_reads
rd_rule LdstKit.loadUProg LdstKit.loadUProg_reads
rd_rule LdstKit.storeUProg LdstKit.storeUProg_reads
rd_rule LdstKit.litPrefetchProg LdstKit.litPrefetchProg_reads
rd_rule LdstKit.litProg LdstKit.litProg_reads
rd_rule LdstKit.rangePrefetchProg LdstKit.rangePrefetchProg_reads
rd_rule LdstKit.atomicLdProg LdstKit.AtomicReads.atomicLdProg_reads
rd_rule LdstKit.casSingleProg LdstKit.AtomicReads.casSingleProg_reads
rd_rule LdstKit.exclLoadSingleProg LdstKit.AtomicReads.exclLoadSingleProg_reads
rd_rule LdstKit.exclStoreSingleProg LdstKit.AtomicReads.exclStoreSingleProg_reads
rd_rule LdstKit.orderedLoadProg LdstKit.AtomicReads.orderedLoadProg_reads
rd_rule LdstKit.orderedStoreProg LdstKit.AtomicReads.orderedStoreProg_reads
rd_rule LdstKit.rcpcLoadProg LdstKit.AtomicReads.rcpcLoadProg_reads
rd_rule LdstKit.swpSingleProg LdstKit.AtomicReads.swpSingleProg_reads
rd_rule LdstKit.ExclPair.exclStorePairProg LdstKit.ExclPair.exclStorePairProg_reads
rd_rule LdstKit.ExclPair.exclStorePairCUProg LdstKit.ExclPair.exclStorePairCUProg_reads
rd_rule LdstKit.ExclStoreCU.exclStoreCUProg LdstKit.ExclStoreCU.exclStoreCUProg_reads
rd_rule LdstKit.OrderedWB.orderedStoreWBProg LdstKit.OrderedWB.orderedStoreWBProg_reads
rd_rule LdstKit.OrderedWB.rcpcLoadWBProg LdstKit.OrderedWB.rcpcLoadWBProg_reads
rd_rule Forms.LoadStore.Atomic.LDADD.prog Forms.LoadStore.Atomic.LDADD.prog_reads
rd_rule Forms.LoadStore.Atomic.LDADDB.prog Forms.LoadStore.Atomic.LDADDB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDADDH.prog Forms.LoadStore.Atomic.LDADDH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDCLR.prog Forms.LoadStore.Atomic.LDCLR.prog_reads
rd_rule Forms.LoadStore.Atomic.LDCLRB.prog Forms.LoadStore.Atomic.LDCLRB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDCLRH.prog Forms.LoadStore.Atomic.LDCLRH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDEOR.prog Forms.LoadStore.Atomic.LDEOR.prog_reads
rd_rule Forms.LoadStore.Atomic.LDEORB.prog Forms.LoadStore.Atomic.LDEORB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDEORH.prog Forms.LoadStore.Atomic.LDEORH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSET.prog Forms.LoadStore.Atomic.LDSET.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSETB.prog Forms.LoadStore.Atomic.LDSETB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSETH.prog Forms.LoadStore.Atomic.LDSETH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSMAX.prog Forms.LoadStore.Atomic.LDSMAX.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSMAXB.prog Forms.LoadStore.Atomic.LDSMAXB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSMAXH.prog Forms.LoadStore.Atomic.LDSMAXH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSMIN.prog Forms.LoadStore.Atomic.LDSMIN.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSMINB.prog Forms.LoadStore.Atomic.LDSMINB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSMINH.prog Forms.LoadStore.Atomic.LDSMINH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDUMAX.prog Forms.LoadStore.Atomic.LDUMAX.prog_reads
rd_rule Forms.LoadStore.Atomic.LDUMAXB.prog Forms.LoadStore.Atomic.LDUMAXB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDUMAXH.prog Forms.LoadStore.Atomic.LDUMAXH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDUMIN.prog Forms.LoadStore.Atomic.LDUMIN.prog_reads
rd_rule Forms.LoadStore.Atomic.LDUMINB.prog Forms.LoadStore.Atomic.LDUMINB.prog_reads
rd_rule Forms.LoadStore.Atomic.LDUMINH.prog Forms.LoadStore.Atomic.LDUMINH.prog_reads
rd_rule Forms.LoadStore.Ordered.LDAPR_WB.prog Forms.LoadStore.Ordered.LDAPR_WB.prog_reads
rd_rule Forms.LoadStore.Ordered.STLR_WB.prog Forms.LoadStore.Ordered.STLR_WB.prog_reads
rd_rule Forms.LoadStore.Exclusive.STLXP.prog Forms.LoadStore.Exclusive.STLXP.prog_reads
rd_rule Forms.LoadStore.Exclusive.STLXR.prog Forms.LoadStore.Exclusive.STLXR.prog_reads
rd_rule Forms.LoadStore.Exclusive.STLXRB.prog Forms.LoadStore.Exclusive.STLXRB.prog_reads
rd_rule Forms.LoadStore.Exclusive.STLXRH.prog Forms.LoadStore.Exclusive.STLXRH.prog_reads
rd_rule Forms.LoadStore.Exclusive.STXP.prog Forms.LoadStore.Exclusive.STXP.prog_reads
rd_rule Forms.LoadStore.Exclusive.STXR.prog Forms.LoadStore.Exclusive.STXR.prog_reads
rd_rule Forms.LoadStore.Exclusive.STXRB.prog Forms.LoadStore.Exclusive.STXRB.prog_reads
rd_rule Forms.LoadStore.Exclusive.STXRH.prog Forms.LoadStore.Exclusive.STXRH.prog_reads
rd_rule Forms.LoadStore.Atomic.LDCLRP.prog Forms.LoadStore.Atomic.LDCLRP.prog_reads
rd_rule Forms.LoadStore.Atomic.LDSETP.prog Forms.LoadStore.Atomic.LDSETP.prog_reads
rd_rule Forms.LoadStore.Atomic.SWPP.prog Forms.LoadStore.Atomic.SWPP.prog_reads
rd_rule Forms.LoadStore.Exclusive.LDAXP.prog Forms.LoadStore.Exclusive.LDAXP.prog_reads
rd_rule Forms.LoadStore.Exclusive.LDXP.prog Forms.LoadStore.Exclusive.LDXP.prog_reads

private theorem ldst_gprs {r r' : Model.Regs} (h : Agree LdstKit.ldstReads r r') :
    Agree Forms.AddSubShift.readsList r r' :=
  fun l hl => h l (list_sub_of_all (xs := Forms.AddSubShift.readsList) (ys := LdstKit.ldstReads)
    rfl l hl)

private theorem ldst_rd64_agree (n : BitVec 5) :
    SimdAccess.ReadsRegs LdstKit.ldstReads (Forms.AddSubShift.rd64 n) :=
  fun _ _ h => Forms.AddSubShift.rd64_agree n (ldst_gprs h)

private theorem ldst_sub_ls64 : ∀ l ∈ LdstKit.ldstReads, l ∈ LdstKit.ls64Reads :=
  list_sub_of_all rfl
private theorem ls64_sub_lso : ∀ l ∈ LdstKit.ls64Reads, l ∈ LdstKit.lsoReads :=
  list_sub_of_all rfl

private theorem nop_reads {ls : List Loc} : LdstKit.nopProg.Reads ls :=
  .raise (fun _ _ _ => rfl)

private theorem undef_reads {ls : List Loc} : LdstKit.undefProg.Reads ls :=
  .raise (fun _ _ _ => rfl)

private theorem ldst_wbOverlapLD_reads {ls : List Loc} (hl : ∀ l ∈ BtiStep.btiReads, l ∈ ls)
    (b overlap : Bool) {k : Bool → Bool → Prog} (hk : ∀ w u, (k w u).Reads ls) :
    (LdstKit.wbOverlapLD b overlap k).Reads ls := by
  unfold LdstKit.wbOverlapLD
  split
  · refine .choose fun v => ?_
    cases Model.Int.toNatChecked v with
    | zero => exact EodCases.eodW_reads hl b nop_reads
    | succ n => cases n with
      | zero => exact EodCases.eodW_reads hl b undef_reads
      | succ n => cases n with
        | zero => exact EodCases.eodW_reads hl b (hk true true)
        | succ _ => exact EodCases.eodW_reads hl b (hk false false)
  · exact EodCases.eodW_reads hl b (hk true false)

private theorem ldst_wbOverlapST_reads {ls : List Loc} (hl : ∀ l ∈ BtiStep.btiReads, l ∈ ls)
    (b overlap : Bool) {k : Bool → Prog} (hk : ∀ u, (k u).Reads ls) :
    (LdstKit.wbOverlapST b overlap k).Reads ls := by
  unfold LdstKit.wbOverlapST
  split
  · refine .choose fun v => ?_
    cases Model.Int.toNatChecked v with
    | zero => exact EodCases.eodW_reads hl b (hk false)
    | succ n => cases n with
      | zero => exact EodCases.eodW_reads hl b nop_reads
      | succ n => cases n with
        | zero => exact EodCases.eodW_reads hl b undef_reads
        | succ _ => exact EodCases.eodW_reads hl b (hk true)
  · exact EodCases.eodW_reads hl b (hk false)

private theorem ldst_ldpOverlap_reads {ls : List Loc} (hl : ∀ l ∈ BtiStep.btiReads, l ∈ ls)
    (b overlap : Bool) {k : Bool → Prog} (hk : ∀ u, (k u).Reads ls) :
    (LdstKit.ldpOverlap b overlap k).Reads ls := by
  unfold LdstKit.ldpOverlap
  split
  · refine .choose fun v => ?_
    cases Model.Int.toNatChecked v with
    | zero => exact EodCases.eodW_reads hl b nop_reads
    | succ n => cases n with
      | zero => exact EodCases.eodW_reads hl b undef_reads
      | succ _ => exact EodCases.eodW_reads hl b (hk true)
  · exact EodCases.eodW_reads hl b (hk false)

private theorem ldst_pairOverlapLD_reads {ls : List Loc} (hl : ∀ l ∈ BtiStep.btiReads, l ∈ ls)
    (b ovWB ovLDP wb0 : Bool) {k : Bool → Bool → Bool → Prog}
    (hk : ∀ a c d, (k a c d).Reads ls) :
    (LdstKit.pairOverlapLD b ovWB ovLDP wb0 k).Reads ls := by
  unfold LdstKit.pairOverlapLD
  split
  · refine .choose fun v => ?_
    cases Model.Int.toNatChecked v with
    | zero => exact EodCases.eodW_reads hl b nop_reads
    | succ n => cases n with
      | zero => exact EodCases.eodW_reads hl b undef_reads
      | succ n => cases n with
        | zero => exact ldst_ldpOverlap_reads hl b ovLDP fun rtU => hk rtU true wb0
        | succ _ => exact ldst_ldpOverlap_reads hl b ovLDP fun rtU => hk rtU false false
  · exact ldst_ldpOverlap_reads hl b ovLDP fun rtU => hk rtU false wb0

private theorem ldst_regDecode_reads {ls : List Loc} (hl : ∀ l ∈ BtiStep.btiReads, l ∈ ls)
    (ok b : Bool) (ks : List Nat) {k : Prog} (hk : k.Reads ls) :
    (LdstKit.regDecode ok b ks k).Reads ls := by
  unfold LdstKit.regDecode
  split
  · exact BtiStep.bumps_reads ks _ (EodCases.eodW_reads hl b hk)
  · exact EodCases.eodW_reads hl b undef_reads

private theorem ldst_setBase_reads (Rn : BitVec 5) (v : BitVec 64) {k : Prog}
    (hk : k.Reads LdstKit.ldstReads) :
    (LdstKit.setBase Rn v k).Reads LdstKit.ldstReads := by
  unfold LdstKit.setBase
  split
  · exact .setRegs (fun _ _ _ _ _ _ l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · rfl
      · nomatch hl) hk
  · exact LdstKit.setX_reads Rn v hk

private theorem ldst_wbTail_reads (Rn : BitVec 5) (wb wbU : Bool) (addr : BitVec 64) :
    (LdstKit.wbTail Rn wb wbU addr).Reads LdstKit.ldstReads := by
  unfold LdstKit.wbTail
  cases wb
  · exact LdstKit.speTail_reads
  · cases wbU
    · exact ldst_setBase_reads Rn addr LdstKit.speTail_reads
    · exact .choose fun v => ldst_setBase_reads Rn v LdstKit.speTail_reads

private theorem ldst_storeDataProg_reads (dsz : Nat) (Rt : BitVec 5) (rtU : Bool)
    {k : BitVec dsz → Prog} (hk : ∀ d, (k d).Reads LdstKit.ldstReads) :
    (LdstKit.storeDataProg dsz Rt rtU k).Reads LdstKit.ldstReads := by
  unfold LdstKit.storeDataProg
  cases rtU
  · exact .peek (fun _ _ h => LdstKit.storeData_agree dsz Rt h) hk
  · exact .choose fun _ => hk _

private theorem ldst_bigEndProg_reads {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads LdstKit.ldstReads) :
    (LdstKit.bigEndProg k).Reads LdstKit.ldstReads := by
  unfold LdstKit.bigEndProg
  refine .bump (.skip (fun _ _ h => LdstKit.regime0Sites_agree (LdstKit.sysEq_of_agree h))
    (.bump (.peek (fun _ _ h => ?_) hk)))
  unfold LdstKit.bigEnd
  rw [LdstKit.sctlr0_agree (LdstKit.sysEq_of_agree h)]

private theorem ldst_setPair_reads (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5)
    (v1 v2 : BitVec dsz) {k : Prog} (hk : k.Reads LdstKit.ldstReads) :
    (LdstKit.setPair dsz signed rtU Rt Rt2 v1 v2 k).Reads LdstKit.ldstReads := by
  unfold LdstKit.setPair
  split
  · exact .choose fun _ => .choose fun _ =>
      LdstKit.setX_reads Rt _ (LdstKit.setX_reads Rt2 _ hk)
  · exact LdstKit.setX_reads Rt _ (LdstKit.setX_reads Rt2 _ hk)

private theorem ldst_loadProg_reads (l1 l2 dsz regsize : Nat) (signed : Bool)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU tc : Bool) :
    (LdstKit.loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc).Reads
      LdstKit.ldstReads := by
  unfold LdstKit.loadProg
  exact .bump (.bump (LdstKit.accGPRProg_reads _ _ _ fun _ =>
    LdstKit.baseProg_reads Rn fun _ =>
      .call (fun _ _ _ => rfl) fun _ =>
        LdstKit.setX_reads Rt _ (ldst_wbTail_reads Rn wb wbU _)))

private theorem ldst_storeProg_reads (l1 l2 dsz : Nat)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool) :
    (LdstKit.storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc).Reads LdstKit.ldstReads := by
  unfold LdstKit.storeProg
  exact .bump (.bump (LdstKit.accGPRProg_reads _ _ _ fun _ =>
    LdstKit.baseProg_reads Rn fun _ =>
      ldst_storeDataProg_reads dsz Rt rtU fun _ =>
        .call (fun _ _ _ => rfl) fun _ => ldst_wbTail_reads Rn wb wbU _))

private theorem ldst_pairLoadProg_reads (dsz : Nat) (signed : Bool)
    (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool) :
    (LdstKit.pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU tc).Reads
      LdstKit.ldstReads := by
  unfold LdstKit.pairLoadProg
  refine .bump (.bump (.bump (LdstKit.accGPRProg_reads _ _ _ fun _ =>
    LdstKit.baseProg_reads Rn fun _ => .test (fun s s' h => ?_) ?_ ?_)))
  · rw [FeatureGate.feature_agree .FEAT_LSE2 h ldst_feat]
  · exact .call (fun _ _ _ => rfl) fun _ => ldst_bigEndProg_reads fun _ =>
      ldst_setPair_reads dsz signed rtU Rt Rt2 _ _ (ldst_wbTail_reads Rn wb wbU _)
  · exact .call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ =>
      ldst_setPair_reads dsz signed rtU Rt Rt2 _ _ (ldst_wbTail_reads Rn wb wbU _)

private theorem ldst_pairStoreProg_reads (dsz : Nat)
    (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool) :
    (LdstKit.pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc).Reads LdstKit.ldstReads := by
  unfold LdstKit.pairStoreProg
  refine .bump (.bump (.bump (LdstKit.accGPRProg_reads _ _ _ fun _ =>
    LdstKit.baseProg_reads Rn fun _ =>
      ldst_storeDataProg_reads dsz Rt _ fun _ =>
        ldst_storeDataProg_reads dsz Rt2 _ fun _ =>
          test_featureAt_reads .FEAT_LSE2 ldst_feat ?_ ?_)))
  · exact .bump (ldst_bigEndProg_reads fun _ =>
      .call (fun _ _ _ => rfl) fun _ => ldst_wbTail_reads Rn wb wbU _)
  · exact .call (fun _ _ _ => rfl) fun _ =>
      .call (fun _ _ _ => rfl) fun _ => ldst_wbTail_reads Rn wb wbU _

private theorem ldst_pairLoadNAProg_reads (dsz : Nat)
    (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool) :
    (LdstKit.pairLoadNAProg dsz Rn Rt Rt2 offset rtU tc).Reads LdstKit.ldstReads := by
  unfold LdstKit.pairLoadNAProg
  refine .bump (.bump (.bump (LdstKit.accGPRProg_reads _ _ _ fun _ =>
    LdstKit.baseProg_reads Rn fun _ => test_featureAt_reads .FEAT_LSE2 ldst_feat ?_ ?_)))
  · exact .call (fun _ _ _ => rfl) fun _ => ldst_bigEndProg_reads fun _ =>
      ldst_setPair_reads dsz false rtU Rt Rt2 _ _ LdstKit.speTail_reads
  · exact .call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ =>
      ldst_setPair_reads dsz false rtU Rt Rt2 _ _ LdstKit.speTail_reads

private theorem ldst_pairStoreNAProg_reads (dsz : Nat)
    (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool) :
    (LdstKit.pairStoreNAProg dsz Rn Rt Rt2 offset rtU tc).Reads LdstKit.ldstReads := by
  unfold LdstKit.pairStoreNAProg
  exact .bump (.bump (.bump (LdstKit.accGPRProg_reads _ _ _ fun _ =>
    LdstKit.baseProg_reads Rn fun _ =>
      ldst_storeDataProg_reads dsz Rt _ fun _ =>
        ldst_storeDataProg_reads dsz Rt2 _ fun _ =>
          .call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ =>
            LdstKit.speTail_reads)))

private theorem ldst_prefetchProg_reads (l1 l2 : Nat) (Rn : BitVec 5) (tc : Bool) :
    (LdstKit.prefetchProg l1 l2 Rn tc).Reads LdstKit.ldstReads := by
  unfold LdstKit.prefetchProg
  exact .bump (.bump (LdstKit.accGPRProg_reads _ _ _ fun _ =>
    LdstKit.pbaseProg_reads Rn fun _ => .bump LdstKit.speTail_reads))

private theorem ldst_regPrefetchProg_reads (Rn Rm : BitVec 5) (tc : Bool) :
    (LdstKit.regPrefetchProg Rn Rm tc).Reads LdstKit.ldstReads := by
  unfold LdstKit.regPrefetchProg
  exact .peek (ldst_rd64_agree Rm) fun _ =>
    BtiStep.bumps_reads _ _ (ldst_prefetchProg_reads _ _ Rn tc)

private theorem ldst_regLoadProg_reads (dsz regsize : Nat) (signed : Bool)
    (Rn Rt Rm : BitVec 5) (ext : Model.ExtendType) (sh : Nat) :
    (LdstKit.regLoadProg dsz regsize signed Rn Rt Rm ext sh).Reads LdstKit.ldstReads := by
  unfold LdstKit.regLoadProg
  exact .peek (ldst_rd64_agree Rm) fun _ =>
    BtiStep.bumps_reads _ _ (ldst_loadProg_reads _ _ dsz regsize signed Rn Rt _ false false false _)

private theorem ldst_regStoreProg_reads (dsz : Nat)
    (Rn Rt Rm : BitVec 5) (ext : Model.ExtendType) (sh : Nat) :
    (LdstKit.regStoreProg dsz Rn Rt Rm ext sh).Reads LdstKit.ldstReads := by
  unfold LdstKit.regStoreProg
  exact .peek (ldst_rd64_agree Rm) fun _ =>
    BtiStep.bumps_reads _ _ (ldst_storeProg_reads _ _ dsz Rn Rt _ false false false false _)

rd_rule LdstKit.wbOverlapLD ldst_wbOverlapLD_reads
rd_rule LdstKit.wbOverlapST ldst_wbOverlapST_reads
rd_rule LdstKit.ldpOverlap ldst_ldpOverlap_reads
rd_rule LdstKit.pairOverlapLD ldst_pairOverlapLD_reads
rd_rule LdstKit.regDecode ldst_regDecode_reads
rd_rule LdstKit.loadProg ldst_loadProg_reads
rd_rule LdstKit.storeProg ldst_storeProg_reads
rd_rule LdstKit.pairLoadProg ldst_pairLoadProg_reads
rd_rule LdstKit.pairStoreProg ldst_pairStoreProg_reads
rd_rule LdstKit.pairLoadNAProg ldst_pairLoadNAProg_reads
rd_rule LdstKit.pairStoreNAProg ldst_pairStoreNAProg_reads
rd_rule LdstKit.prefetchProg ldst_prefetchProg_reads
rd_rule LdstKit.regPrefetchProg ldst_regPrefetchProg_reads
rd_rule LdstKit.regLoadProg ldst_regLoadProg_reads
rd_rule LdstKit.regStoreProg ldst_regStoreProg_reads

private theorem ldst_ldraProg_reads (Rn Rt : BitVec 5) (offset : BitVec 64)
    (keyA wb0 tc : Bool) :
    (LdstKit.ldraProg Rn Rt offset keyA wb0 tc).Reads LdstKit.ldstReads := by
  have htail (wb wbU : Bool) (acc : Model.AccessDescriptor) :
      (LdstKit.ldraTail Rn Rt offset keyA wb wbU acc).Reads LdstKit.ldstReads := by
    unfold LdstKit.ldraTail LdstKit.ldraBase
    have hk : ∀ b : BitVec 64, (Prog.call (fun _ => LdstKit.ldraAuth keyA b) fun a =>
        LdstKit.spCheckIf Rn (Prog.call (fun _ => Call.mem (Mem.Call.read (a + offset) 8 acc))
          fun d => LdstKit.setX Rt d (LdstKit.wbTail Rn wb wbU (a + offset)))).Reads
        LdstKit.ldstReads := fun _ =>
      .call (fun _ _ _ => rfl) fun _ => by
        unfold LdstKit.spCheckIf
        split
        · exact LdstKit.spCheckProg_reads (.call (fun _ _ _ => rfl) fun _ =>
            LdstKit.setX_reads Rt _ (ldst_wbTail_reads Rn wb wbU _))
        · exact .call (fun _ _ _ => rfl) fun _ =>
            LdstKit.setX_reads Rt _ (ldst_wbTail_reads Rn wb wbU _)
    split
    · exact .peek (fun _ _ h => (LdstKit.sysEq_of_agree h).sp) hk
    · exact .peek (ldst_rd64_agree Rn) hk
  unfold LdstKit.ldraProg
  refine .bump (LdstKit.accGPRProg_reads _ _ _ fun acc => ?_)
  unfold LdstKit.ldraOverlap
  split
  · refine .choose fun v => ?_
    cases Model.Int.toNatChecked v with
    | zero => exact nop_reads
    | succ n => cases n with
      | zero => exact undef_reads
      | succ n => cases n with
        | zero => exact htail true true acc
        | succ _ => exact htail false false acc
  · exact htail wb0 false acc

private theorem ls64_hcrx_agree {r r' : Model.Regs} (h : Agree LdstKit.ls64Reads r r') :
    Model.Register.HCRX_EL2.get r = Model.Register.HCRX_EL2.get r' := by
  have := congrArg (fun q : Model.Regs => q.bank_BitVec_64 .HCRX_EL2)
    (h (Loc.bBitVec_64 .HCRX_EL2) (by decide))
  simpa [Loc.copy] using this

private theorem ls64_bigEnd_reads {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads LdstKit.ls64Reads) :
    (LdstKit.BigEnd.bigEndProg k).Reads LdstKit.ls64Reads := by
  unfold LdstKit.BigEnd.bigEndProg
  refine .bump (.skip (fun _ _ h => congrArg (· ++ [667]) (LdstKit.regime0Sites_agree
      (LdstKit.sysEq_of_agree (fun l hl => h l (ldst_sub_ls64 l hl)))))
    (.peek (fun _ _ h => ?_) hk))
  unfold LdstKit.BigEnd.bigEnd0
  rw [LdstKit.sctlr0_agree (LdstKit.sysEq_of_agree (fun l hl => h l (ldst_sub_ls64 l hl)))]

private theorem lsv_trap_reads {ls : List Loc} (hpc : Loc.field RField._PC ∈ ls) (el : BitVec 2) :
    (LdstKit.lsvTrapProg el).Reads ls := by
  unfold LdstKit.lsvTrapProg
  refine .choose fun _ => .choose fun _ => .choose fun _ => .call (fun s s''' h => ?_) fun _ =>
      .done
  have hp := congrArg (fun q : Model.Regs => q._PC) (h (Loc.field RField._PC) hpc)
  simp only [Loc.copy] at hp; rw [hp]

private theorem lso_trap_reads {ls : List Loc} (hpc : Loc.field RField._PC ∈ ls) (el : BitVec 2) :
    (LdstKit.lsoTrapProg el).Reads ls := by
  unfold LdstKit.lsoTrapProg
  refine .choose fun _ => .choose fun _ => .choose fun _ => .call (fun s s''' h => ?_) fun _ =>
      .done
  have hp := congrArg (fun q : Model.Regs => q._PC) (h (Loc.field RField._PC) hpc)
  simp only [Loc.copy] at hp; rw [hp]

private theorem ls64_trap_reads {ls : List Loc} (hpc : Loc.field RField._PC ∈ ls) (el : BitVec 2) :
    (LdstKit.ls64TrapProg el).Reads ls := by
  unfold LdstKit.ls64TrapProg
  refine .choose fun _ => .choose fun _ => .choose fun _ => .call (fun s s' h => ?_) fun _ => .done
  have hp := congrArg (fun q : Model.Regs => q._PC) (h (Loc.field RField._PC) hpc)
  simp only [Loc.copy] at hp
  rw [hp]

private theorem ls64_acc_reads (memop : Model.MemOp) (tc : Bool)
    {k : Model.AccessDescriptor → Prog} (hk : ∀ a, (k a).Reads LdstKit.ls64Reads) :
    (LdstKit.accLS64Prog memop tc k).Reads LdstKit.ls64Reads := by
  unfold LdstKit.accLS64Prog
  refine .choose fun D => .skip (fun _ _ h =>
      LdstKit.accSites_agree (LdstKit.sysEq_of_agree (fun l hl => h l (ldst_sub_ls64 l hl))))
    (.peek (fun _ _ h => ?_) hk)
  unfold LdstKit.accLS640
  dsimp only
  have hg := LdstKit.accGPR0_agree (LdstKit.sysEq_of_agree (fun l hl => h l (ldst_sub_ls64 l hl)))
      memop false tc D
  rw [hg]

private theorem ls64_base_reads (Rn : BitVec 5) {k : BitVec 64 → Prog}
    (hk : ∀ a, (k a).Reads LdstKit.ls64Reads) :
    (LdstKit.baseProg Rn k).Reads LdstKit.ls64Reads := by
  unfold LdstKit.baseProg
  split
  · unfold LdstKit.spCheckProg
    have hp : (Prog.peek (fun r : Model.Regs => r.SP_EL0) k).Reads LdstKit.ls64Reads :=
      .peek (fun _ _ h => (LdstKit.sysEq_of_agree (fun l hl => h l (ldst_sub_ls64 l hl))).sp) hk
    exact .bump (.skip (fun _ _ h => congrArg (· ++ [667]) (LdstKit.regime0Sites_agree
        (LdstKit.sysEq_of_agree (fun l hl => h l (ldst_sub_ls64 l hl)))))
      (.test (fun _ _ h => LdstKit.spBad_agree
        (LdstKit.sysEq_of_agree (fun l hl => h l (ldst_sub_ls64 l hl))))
        (.call (fun _ _ _ => rfl) fun _ => hp) hp))
  · exact .peek (fun _ _ h => ldst_rd64_agree Rn _ _ (fun l hl => h l (ldst_sub_ls64 l hl))) hk

private theorem ls64_st64Lower_reads (Rt : BitVec 5) (i : Nat) (d : BitVec 512)
    (k : BitVec 512 → Prog) (hk : ∀ x, (k x).Reads LdstKit.ls64Reads) :
    (LdstKit.st64Lower Rt i d k).Reads LdstKit.ls64Reads := by
  unfold LdstKit.st64Lower
  exact .peek (fun _ _ h => ldst_rd64_agree _ _ _ (fun l hl => h l (ldst_sub_ls64 l hl))) fun _ =>
    ls64_bigEnd_reads fun _ => hk _

private theorem ls64_hcrxAvail_agree {r r' : Model.Regs} (h : Agree LdstKit.ldstReads r r') :
    Forms.Branch.hcrxAvailable r = Forms.Branch.hcrxAvailable r' := by
  have e := LdstKit.sysEq_of_agree h
  have hscr : Model.Register.SCR_EL3.get r = Model.Register.SCR_EL3.get r' :=
    e.b64 .SCR_EL3 (by decide)
  unfold Forms.Branch.hcrxAvailable
  have he3 : SimdAccess.hasEL3 r = SimdAccess.hasEL3 r' := by
    unfold SimdAccess.hasEL3; exact FeatureGate.feature_agree .FEAT_AA64EL3 h ldst_feat
  rw [FeatureGate.feature_agree .FEAT_HCX h ldst_feat, he3, hscr]

private theorem ls64_check_reads {k : Prog} (hk : k.Reads LdstKit.ls64Reads) :
    (LdstKit.ls64Check k).Reads LdstKit.ls64Reads := by
  have hs : ∀ r r', Agree LdstKit.ls64Reads r r' →
      LdstKit.ls64Sites r = LdstKit.ls64Sites r' ∧
      LdstKit.ls64Trap r = LdstKit.ls64Trap r' ∧
      LdstKit.ls64El r = LdstKit.ls64El r' := by
    intro r r' h
    have hl : Agree LdstKit.ldstReads r r' := fun l hl => h l (ldst_sub_ls64 l hl)
    have e := LdstKit.sysEq_of_agree hl
    have hh := ls64_hcrx_agree h
    have hha := LdstKit.hostAt_agree e
    have hhs := LdstKit.hostSites_agree e
    have he2 := LdstKit.el2At_agree e
    have he2s := LdstKit.el2Sites_agree e
    have hs1 : Model.Register.SCTLR_EL1.get r = Model.Register.SCTLR_EL1.get r' :=
      e.b64 .SCTLR_EL1 (by decide)
    have hs2 : Model.Register.SCTLR_EL2.get r = Model.Register.SCTLR_EL2.get r' :=
      e.b64 .SCTLR_EL2 (by decide)
    have hhcr : Model.Register.HCR_EL2.get r = Model.Register.HCR_EL2.get r' :=
      e.b64 .HCR_EL2 (by decide)
    have h1 : LdstKit.ls64Trap1 r = LdstKit.ls64Trap1 r' := by
      unfold LdstKit.ls64Trap1 LdstKit.enALS2 LdstKit.enALS1; rw [hha, hs2, hs1]
    have h2 : LdstKit.ls64Hcrx r = LdstKit.ls64Hcrx r' := by
      unfold LdstKit.ls64Hcrx; rw [h1, he2, hha]
    have h3 := ls64_hcrxAvail_agree hl
    have htge : SimdAccess.hcrTge r = SimdAccess.hcrTge r' := by
      unfold SimdAccess.hcrTge; rw [hhcr]
    refine ⟨?_, ?_, ?_⟩
    · unfold LdstKit.ls64Sites; rw [hhs, hha, he2s, he2, h1, h2, h3]
    · unfold LdstKit.ls64Trap LdstKit.enALSx; rw [h2, h3, hh, h1]
    · unfold LdstKit.ls64El; rw [h2, hha, he2, htge]
  unfold LdstKit.ls64Check
  refine .skip (fun r r' h => (hs r r' h).1) (.peek (fun r r' h => ?_) fun p => ?_)
  · rw [(hs r r' h).2.1, (hs r r' h).2.2]
  · split
    · exact ls64_trap_reads (ls := LdstKit.ls64Reads) (by decide) p.2
    · exact hk

private theorem lsv_check_reads {k : Prog} (hk : k.Reads LdstKit.ls64Reads) :
    (LdstKit.lsvCheck k).Reads LdstKit.ls64Reads := by
  have hs : ∀ r r', Agree LdstKit.ls64Reads r r' →
      LdstKit.lsvSites r = LdstKit.lsvSites r' ∧
      LdstKit.lsvTrap r = LdstKit.lsvTrap r' ∧
      LdstKit.lsvEl r = LdstKit.lsvEl r' := by
    intro r r' h
    have hl : Agree LdstKit.ldstReads r r' := fun l hl => h l (ldst_sub_ls64 l hl)
    have e := LdstKit.sysEq_of_agree hl
    have hh := ls64_hcrx_agree h
    have hha := LdstKit.hostAt_agree e
    have hhs := LdstKit.hostSites_agree e
    have he2 := LdstKit.el2At_agree e
    have he2s := LdstKit.el2Sites_agree e
    have hs1 : Model.Register.SCTLR_EL1.get r = Model.Register.SCTLR_EL1.get r' :=
      e.b64 .SCTLR_EL1 (by decide)
    have hs2 : Model.Register.SCTLR_EL2.get r = Model.Register.SCTLR_EL2.get r' :=
      e.b64 .SCTLR_EL2 (by decide)
    have hhcr : Model.Register.HCR_EL2.get r = Model.Register.HCR_EL2.get r' :=
      e.b64 .HCR_EL2 (by decide)
    have h1 : LdstKit.lsvTrap1 r = LdstKit.lsvTrap1 r' := by
      unfold LdstKit.lsvTrap1 LdstKit.enASR2 LdstKit.enASR1; rw [hha, hs2, hs1]
    have h2 : LdstKit.lsvHcrx r = LdstKit.lsvHcrx r' := by
      unfold LdstKit.lsvHcrx; rw [h1, he2, hha]
    have h3 := ls64_hcrxAvail_agree hl
    have htge : SimdAccess.hcrTge r = SimdAccess.hcrTge r' := by
      unfold SimdAccess.hcrTge; rw [hhcr]
    refine ⟨?_, ?_, ?_⟩
    · unfold LdstKit.lsvSites; rw [hhs, hha, he2s, he2, h1, h2, h3]
    · unfold LdstKit.lsvTrap LdstKit.enASRx; rw [h2, h3, hh, h1]
    · unfold LdstKit.lsvEl; rw [h2, hha, he2, htge]
  unfold LdstKit.lsvCheck
  refine .skip (fun r r' h => (hs r r' h).1) (.peek (fun r r' h => ?_) fun p => ?_)
  · rw [(hs r r' h).2.1, (hs r r' h).2.2]
  · split
    · exact lsv_trap_reads (ls := LdstKit.ls64Reads) (by decide) p.2
    · exact hk

private theorem ldst_ld64Prog_reads (Rn Rt : BitVec 5) (tc : Bool) :
    (LdstKit.ld64Prog Rn Rt tc).Reads LdstKit.ls64Reads := by
  unfold LdstKit.ld64Prog
  refine ls64_check_reads (.bump (.bump (ls64_acc_reads _ tc fun _ =>
    ls64_base_reads Rn fun _ => .call (fun _ _ _ => rfl) fun data => ?_)))
  refine RangeTransfer.program_property (fun p => p.Reads LdstKit.ls64Reads) 8
    (LdstKit.ld64Lower data Rt) () (fun _ => LdstKit.speTail) ?_
    (fun _ => reads_mono ldst_sub_ls64 LdstKit.speTail_reads)
  intro i _ k hk
  unfold LdstKit.ld64Lower
  refine ls64_bigEnd_reads fun _ => ?_
  generalize Rt + BitVec.ofNat 5 i = d
  unfold LdstKit.setX
  refine .setRegs (fun _ _ _ _ _ _ l hl => ?_) (hk ())
  unfold LdstKit.xFp at hl
  split at hl
  · rename_i hrange
    have hne : d.toNat ≠ 31 := by omega
    simp only [List.mem_singleton] at hl
    subst l
    simp [Forms.AddSubShift.writeX64, hne, Loc.copy, Forms.AddSubShift.set_after]
  · simp at hl

private theorem ldst_st64bProg_reads (Rn Rt : BitVec 5) (tc : Bool) :
    (LdstKit.st64bProg Rn Rt tc).Reads LdstKit.ls64Reads := by
  unfold LdstKit.st64bProg LdstKit.st64Prog
  refine ls64_check_reads (.choose fun d0 => .bump (.bump (ls64_acc_reads _ tc fun _ => ?_)))
  refine RangeTransfer.program_property (fun p => p.Reads LdstKit.ls64Reads) 8
    (LdstKit.st64Lower Rt) d0 _ (ls64_st64Lower_reads Rt) fun _ =>
      ls64_base_reads Rn fun _ => .call (fun _ _ _ => rfl) fun _ =>
        reads_mono ldst_sub_ls64 LdstKit.speTail_reads

private theorem ldst_stvProg_reads (Rn Rt Rs : BitVec 5) (tc : Bool) :
    (LdstKit.stvProg Rn Rt Rs tc).Reads LdstKit.ls64Reads := by
  unfold LdstKit.stvProg
  refine lsv_check_reads (.choose fun d0 => .bump (.bump (ls64_acc_reads _ tc fun _ => ?_)))
  refine RangeTransfer.program_property (fun p => p.Reads LdstKit.ls64Reads) 8
    (LdstKit.st64Lower Rt) d0 _ (ls64_st64Lower_reads Rt) fun _ =>
      ls64_base_reads Rn fun _ => .call (fun _ _ _ => rfl) fun st =>
        reads_mono ldst_sub_ls64 (by
          unfold LdstKit.statusProg
          split
          · exact LdstKit.speTail_reads
          · exact LdstKit.setX_reads Rs st LdstKit.speTail_reads)

rd_rule LdstKit.ldraProg ldst_ldraProg_reads
rd_rule LdstKit.ld64Prog ldst_ld64Prog_reads
rd_rule LdstKit.st64bProg ldst_st64bProg_reads
rd_rule LdstKit.stvProg ldst_stvProg_reads

private theorem lso_check_reads {k : Prog} (hk : k.Reads LdstKit.lsoReads) :
    (LdstKit.lsoCheck k).Reads LdstKit.lsoReads := by
  have hs : ∀ r r', Agree LdstKit.lsoReads r r' →
      LdstKit.lsoSites r = LdstKit.lsoSites r' ∧
      LdstKit.lsoTrap r = LdstKit.lsoTrap r' ∧
      LdstKit.lsoUndef r = LdstKit.lsoUndef r' ∧
      LdstKit.lsoEl r = LdstKit.lsoEl r' := by
    intro r r' h
    have hs64 : Agree LdstKit.ls64Reads r r' := fun l hl => h l (ls64_sub_lso l hl)
    have hl : Agree LdstKit.ldstReads r r' := fun l hl => hs64 l (ldst_sub_ls64 l hl)
    have e := LdstKit.sysEq_of_agree hl
    have hh := ls64_hcrx_agree hs64
    have hha := LdstKit.hostAt_agree e
    have hhs := LdstKit.hostSites_agree e
    have he2 := LdstKit.el2At_agree e
    have he2s := LdstKit.el2Sites_agree e
    have he3 := LdstKit.haveEL_agree e Model.EL3
    have hs1 : Model.Register.SCTLR_EL1.get r = Model.Register.SCTLR_EL1.get r' :=
      e.b64 .SCTLR_EL1 (by decide)
    have hs2 : Model.Register.SCTLR_EL2.get r = Model.Register.SCTLR_EL2.get r' :=
      e.b64 .SCTLR_EL2 (by decide)
    have hhcr : Model.Register.HCR_EL2.get r = Model.Register.HCR_EL2.get r' :=
      e.b64 .HCR_EL2 (by decide)
    have hscr : Model.Register.SCR_EL3.get r = Model.Register.SCR_EL3.get r' :=
      e.b64 .SCR_EL3 (by decide)
    have hed : Model.Register._EDSCR.get r = Model.Register._EDSCR.get r' := by
      have := congrArg (fun q : Model.Regs => q.bank_BitVec_32 ._EDSCR)
        (h (Loc.bBitVec_32 ._EDSCR) (by decide))
      simpa [Loc.copy] using this
    have hmd : Model.Register.MDCCSR_EL0.get r = Model.Register.MDCCSR_EL0.get r' := by
      have := congrArg (fun q : Model.Regs => q.bank_BitVec_64 .MDCCSR_EL0)
        (h (Loc.bBitVec_64 .MDCCSR_EL0) (by decide))
      simpa [Loc.copy] using this
    have h1 : LdstKit.lsoTrap1 r = LdstKit.lsoTrap1 r' := by
      unfold LdstKit.lsoTrap1 LdstKit.enAS02 LdstKit.enAS01; rw [hha, hs2, hs1]
    have h2 : LdstKit.lsoHcrx r = LdstKit.lsoHcrx r' := by
      unfold LdstKit.lsoHcrx; rw [h1, he2, hha]
    have h3 := ls64_hcrxAvail_agree hl
    have htge : SimdAccess.hcrTge r = SimdAccess.hcrTge r' := by
      unfold SimdAccess.hcrTge; rw [hhcr]
    have htb : LdstKit.lsoTrapB r = LdstKit.lsoTrapB r' := by
      unfold LdstKit.lsoTrapB LdstKit.enAS0x; rw [h2, h3, hh, h1]
    have heb : LdstKit.lsoElB r = LdstKit.lsoElB r' := by
      unfold LdstKit.lsoElB; rw [h2, hha, he2, htge]
    have hsc : LdstKit.scrAS0 r = LdstKit.scrAS0 r' := by
      unfold LdstKit.scrAS0; rw [hscr]
    have hu : SimdAccess.el3TrapUndefined r = SimdAccess.el3TrapUndefined r' := by
      unfold SimdAccess.el3TrapUndefined haltedAt
      rw [hed, hmd]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold LdstKit.lsoSites; rw [hhs, hha, he2s, he2, h1, h2, h3]
    · unfold LdstKit.lsoTrap; rw [htb, he3, hsc]
    · unfold LdstKit.lsoUndef; rw [htb, hu]
    · unfold LdstKit.lsoEl; rw [htb, heb]
  unfold LdstKit.lsoCheck
  refine .skip (fun r r' h => (hs r r' h).1) (.peek (fun r r' h => ?_) fun p => ?_)
  · rw [(hs r r' h).2.1, (hs r r' h).2.2.1, (hs r r' h).2.2.2]
  · split
    · split
      · exact undef_reads
      · exact lso_trap_reads (ls := LdstKit.lsoReads) (by decide) p.2.2
    · exact hk

private theorem rangeFrom_reads {α : Type} {ls : List Loc} (start count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (init : α) (after : α → Prog)
    (hstep : ∀ i a k, (∀ a', (k a').Reads ls) → (step i a k).Reads ls)
    (hafter : ∀ a, (after a).Reads ls) :
    (RangeTransfer.programFrom start count step init after).Reads ls := by
  induction count generalizing start init with
  | zero => exact hafter init
  | succ n ih => exact hstep start init _ fun a' => ih (start + 1) a'

private theorem ldst_stvoProg_reads (Rn Rt Rs : BitVec 5) (tc : Bool) :
    (LdstKit.stvoProg Rn Rt Rs tc).Reads LdstKit.lsoReads := by
  unfold LdstKit.stvoProg
  refine lso_check_reads (.choose fun d0 => .bump (.choose fun v0 => ?_))
  unfold LdstKit.accLS64Prog
  exact .choose fun D => .skip (fun _ _ h =>
      LdstKit.accSites_agree (LdstKit.sysEq_of_agree (fun l hl =>
        h l (ls64_sub_lso l (ldst_sub_ls64 l hl)))))
    (.peek (fun _ _ h => by
      unfold LdstKit.accLS640; dsimp only
      have hg := LdstKit.accGPR0_agree (LdstKit.sysEq_of_agree (fun l hl =>
        h l (ls64_sub_lso l (ldst_sub_ls64 l hl)))) Model.MemOp.MemOp_STORE false tc D
      rw [hg]) fun acc =>
      .peek (fun _ _ h => ldst_rd64_agree Rt _ _ (fun l hl =>
        h l (ls64_sub_lso l (ldst_sub_ls64 l hl)))) fun xt =>
      .peek (fun _ _ h => by
        have := congrArg (fun q : Model.Regs => q.bank_BitVec_64 .ACCDATA_EL1)
          (h (Loc.bBitVec_64 .ACCDATA_EL1) (by decide))
        simpa [Loc.copy] using this) fun ad =>
      reads_mono ls64_sub_lso (ls64_bigEnd_reads fun be =>
        rangeFrom_reads 1 7
          (LdstKit.st64Lower Rt) (LdstKit.lane0 d0 v0 ad xt be) _
          (ls64_st64Lower_reads Rt) fun _ =>
            ls64_base_reads Rn fun _ => .call (fun _ _ _ => rfl) fun st =>
              reads_mono ldst_sub_ls64 (by
                unfold LdstKit.statusProg
                split
                · exact LdstKit.speTail_reads
                · exact LdstKit.setX_reads Rs st LdstKit.speTail_reads)))

rd_rule LdstKit.stvoProg ldst_stvoProg_reads

public section
theorem rl_0 : Forms.LoadStore.Ldtrsb.data.AllProgs (·.Reads Forms.LoadStore.Ldtrsb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_1 : Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDUMAXH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_2 : Forms.LoadStore.PrfmImm.data.AllProgs (·.Reads Forms.LoadStore.PrfmImm.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_3 : Forms.LoadStore.Ldurb.data.AllProgs (·.Reads Forms.LoadStore.Ldurb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_4 : Forms.LoadStore.St64bv.data.AllProgs (·.Reads Forms.LoadStore.St64bv.data.reads) :=
  eodCases_reads _ _ _ rfl (fun b _ => test_featureAt_and_reads _ _ ls64_feat
    (EodCases.eodW_reads ls64_bti b (ldst_stvProg_reads ..))
    (EodCases.eodW_reads ls64_bti b (.raise fun _ _ _ => rfl)))
theorem rl_5 : Forms.LoadStore.StrbImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.StrbImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_6 : Forms.LoadStore.Stnp.data.AllProgs (·.Reads Forms.LoadStore.Stnp.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_7 : Forms.LoadStore.Ldursb.data.AllProgs (·.Reads Forms.LoadStore.Ldursb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_8 : Forms.LoadStore.Exclusive.LDXP.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.LDXP.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_9 : Forms.LoadStore.Exclusive.STXRH.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STXRH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_10 : Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDUMINH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_11 : Forms.LoadStore.LdrsbImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdrsbImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_12 : Forms.LoadStore.LdpOffset.data.AllProgs
    (·.Reads Forms.LoadStore.LdpOffset.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_13 : Forms.LoadStore.LdrsbReg.data.AllProgs
    (·.Reads Forms.LoadStore.LdrsbReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_14 : Forms.LoadStore.Sttr.data.AllProgs (·.Reads Forms.LoadStore.Sttr.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_15 : Forms.LoadStore.StpPre.data.AllProgs (·.Reads Forms.LoadStore.StpPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_16 : Forms.LoadStore.Ldurh.data.AllProgs (·.Reads Forms.LoadStore.Ldurh.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_17 : Forms.LoadStore.Atomic.LDADDB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDADDB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_18 : Forms.LoadStore.Atomic.LDSET.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSET.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_19 : Forms.LoadStore.StpPost.data.AllProgs
    (·.Reads Forms.LoadStore.StpPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_20 : Forms.LoadStore.LdrReg.data.AllProgs (·.Reads Forms.LoadStore.LdrReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_21 : Forms.LoadStore.LdrhImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdrhImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_22 : Forms.LoadStore.Ldnp.data.AllProgs (·.Reads Forms.LoadStore.Ldnp.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_23 : Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDCLRH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_24 : Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSMINH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_25 : Forms.LoadStore.LdrImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.LdrImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_26 : Forms.LoadStore.LdrImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdrImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_27 : Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STLXRH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_28 : Forms.LoadStore.Ldursw.data.AllProgs (·.Reads Forms.LoadStore.Ldursw.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_29 : Forms.LoadStore.StpOffset.data.AllProgs
    (·.Reads Forms.LoadStore.StpOffset.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_30 : Forms.LoadStore.Prfum.data.AllProgs (·.Reads Forms.LoadStore.Prfum.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_31 : Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDUMAX.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_32 : Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.LDAXP.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_33 : Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDUMAXB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_34 : Forms.LoadStore.Atomic.SWPP.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.SWPP.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_35 : Forms.LoadStore.Atomic.LDADDH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDADDH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_36 : Forms.LoadStore.LdrshImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.LdrshImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_37 : Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STLXRB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_38 : Forms.LoadStore.Ldtrb.data.AllProgs (·.Reads Forms.LoadStore.Ldtrb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_39 : Forms.LoadStore.StrbImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.StrbImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_40 : Forms.LoadStore.Atomic.LDSETH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSETH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_41 : Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
    (·.Reads Forms.LoadStore.Ordered.STLR_WB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_42 : Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSMAX.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_43 : Forms.LoadStore.LdrshReg.data.AllProgs
    (·.Reads Forms.LoadStore.LdrshReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_44 : Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSMIN.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_45 : Forms.LoadStore.Atomic.LDEORH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDEORH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_46 : Forms.LoadStore.Sturh.data.AllProgs (·.Reads Forms.LoadStore.Sturh.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_47 : Forms.LoadStore.LdrswReg.data.AllProgs
    (·.Reads Forms.LoadStore.LdrswReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_48 : Forms.LoadStore.Ldtrh.data.AllProgs (·.Reads Forms.LoadStore.Ldtrh.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_49 : Forms.LoadStore.Exclusive.STXRB.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STXRB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_50 : Forms.LoadStore.Sturb.data.AllProgs (·.Reads Forms.LoadStore.Sturb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_51 : Forms.LoadStore.LdrbReg.data.AllProgs
    (·.Reads Forms.LoadStore.LdrbReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_52 : Forms.LoadStore.Exclusive.STXP.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STXP.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_53 : Forms.LoadStore.LdpswOffset.data.AllProgs
    (·.Reads Forms.LoadStore.LdpswOffset.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_54 : Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
    (·.Reads Forms.LoadStore.Ordered.LDAPR_WB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_55 : Forms.LoadStore.Exclusive.STLXR.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STLXR.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_56 : Forms.LoadStore.Exclusive.STXR.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STXR.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_57 : Forms.LoadStore.Atomic.LDEOR.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDEOR.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_58 : Forms.LoadStore.Ldtrsh.data.AllProgs (·.Reads Forms.LoadStore.Ldtrsh.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_59 : Forms.LoadStore.StrImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.StrImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_60 : Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDUMIN.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_61 : Forms.LoadStore.Ldra.data.AllProgs (·.Reads Forms.LoadStore.Ldra.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_62 : Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSMINB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_63 : Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSMAXB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_64 : Forms.LoadStore.LdrsbImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.LdrsbImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_65 : Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDCLRB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_66 : Forms.LoadStore.Sttrh.data.AllProgs (·.Reads Forms.LoadStore.Sttrh.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_67 : Forms.LoadStore.StrhReg.data.AllProgs
    (·.Reads Forms.LoadStore.StrhReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_68 : Forms.LoadStore.LdrbImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdrbImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_69 : Forms.LoadStore.StrbReg.data.AllProgs
    (·.Reads Forms.LoadStore.StrbReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_70 : Forms.LoadStore.Atomic.LDCLR.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDCLR.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_71 : Forms.LoadStore.Atomic.LDEORB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDEORB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_72 : Forms.LoadStore.StrhImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.StrhImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_73 : Forms.LoadStore.LdrshImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdrshImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_74 : Forms.LoadStore.LdpPre.data.AllProgs (·.Reads Forms.LoadStore.LdpPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_75 : Forms.LoadStore.Exclusive.STLXP.data.AllProgs
    (·.Reads Forms.LoadStore.Exclusive.STLXP.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_76 : Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSMAXH.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_77 : Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDUMINB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_78 : Forms.LoadStore.Stur.data.AllProgs (·.Reads Forms.LoadStore.Stur.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_79 : Forms.LoadStore.Ldur.data.AllProgs (·.Reads Forms.LoadStore.Ldur.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_80 : Forms.LoadStore.Atomic.LDSETB.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSETB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_81 : Forms.LoadStore.Ldtr.data.AllProgs (·.Reads Forms.LoadStore.Ldtr.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_82 : Forms.LoadStore.LdpPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdpPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_83 : Forms.LoadStore.LdrbImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.LdrbImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_84 : Forms.LoadStore.LdrswImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.LdrswImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_85 : Forms.LoadStore.StrReg.data.AllProgs (·.Reads Forms.LoadStore.StrReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_86 : Forms.LoadStore.Atomic.LDSETP.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDSETP.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_87 : Forms.LoadStore.Ld64b.data.AllProgs (·.Reads Forms.LoadStore.Ld64b.data.reads) :=
  eodCases_reads _ _ _ rfl (fun b _ => test_featureAt_and_reads _ _ ls64_feat
    (EodCases.eodW_reads ls64_bti b (ldst_ld64Prog_reads ..))
    (EodCases.eodW_reads ls64_bti b (.raise fun _ _ _ => rfl)))
theorem rl_88 : Forms.LoadStore.LdrhImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.LdrhImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_89 : Forms.LoadStore.StrhImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.StrhImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_90 : Forms.LoadStore.St64bv0.data.AllProgs
    (·.Reads Forms.LoadStore.St64bv0.data.reads) :=
  eodCases_reads _ _ _ rfl (fun b _ => test_featureAt_and_reads _ _ lso_feat
    (EodCases.eodW_reads lso_bti b (ldst_stvoProg_reads ..))
    (EodCases.eodW_reads lso_bti b (.raise fun _ _ _ => rfl)))
theorem rl_91 : Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDCLRP.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_92 : Forms.LoadStore.LdpswPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdpswPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_93 : Forms.LoadStore.Ldursh.data.AllProgs (·.Reads Forms.LoadStore.Ldursh.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_94 : Forms.LoadStore.Sttrb.data.AllProgs (·.Reads Forms.LoadStore.Sttrb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_95 : Forms.LoadStore.PrfmReg.data.AllProgs
    (·.Reads Forms.LoadStore.PrfmReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_96 : Forms.LoadStore.StrImmPre.data.AllProgs
    (·.Reads Forms.LoadStore.StrImmPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_97 : Forms.LoadStore.LdpswPre.data.AllProgs
    (·.Reads Forms.LoadStore.LdpswPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_98 : Forms.LoadStore.LdrswImmPost.data.AllProgs
    (·.Reads Forms.LoadStore.LdrswImmPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_99 : Forms.LoadStore.Ldtrsw.data.AllProgs (·.Reads Forms.LoadStore.Ldtrsw.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_100 : Forms.LoadStore.St64b.data.AllProgs (·.Reads Forms.LoadStore.St64b.data.reads) :=
  eodCases_reads _ _ _ rfl (fun b _ => test_featureAt_and_reads _ _ ls64_feat
    (EodCases.eodW_reads ls64_bti b (ldst_st64bProg_reads ..))
    (EodCases.eodW_reads ls64_bti b (.raise fun _ _ _ => rfl)))
theorem rl_101 : Forms.LoadStore.Atomic.LDADD.data.AllProgs
    (·.Reads Forms.LoadStore.Atomic.LDADD.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rl_102 : Forms.LoadStore.LdrhReg.data.AllProgs
    (·.Reads Forms.LoadStore.LdrhReg.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
end
end IsaWitness.Forms.Table.ReadsLdst
