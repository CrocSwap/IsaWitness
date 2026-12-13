/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPReads.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPReads.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad
public import IsaWitness.ModelIface.Core.P.Kit.VectorResult

public noncomputable section

/-! Register reads of the EL0 SIMD/FP access, SP check, writeback, and statistical sampling. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem vector_access : ∀ l ∈ accessReads, l ∈ vectorMemoryReads := by
  intro l hl
  simp [vectorMemoryReads, VectorResult.reads, hl]

theorem vector_bti : ∀ l ∈ BtiStep.btiReads, l ∈ vectorMemoryReads := by
  intro l hl
  simp [vectorMemoryReads, VectorResult.reads, hl]

private theorem vector_z (i : Fin 32) : Loc.z i ∈ vectorMemoryReads := by
  simp [vectorMemoryReads, VectorResult.reads_z]

private theorem vector_register64 {r r' : Regs} (same : Agree vectorMemoryReads r r')
    (bank : Bank_BitVec_64) (member : Loc.bBitVec_64 bank ∈ vectorMemoryReads) :
    r.bank_BitVec_64 bank = r'.bank_BitVec_64 bank := agree_b64 same bank member

private theorem vector_sp {r r' : Regs} (same : Agree vectorMemoryReads r r') : r.SP_EL0 = r'.SP_EL0
    := by
  have h := congrArg (fun regs : Regs => regs.SP_EL0)
    (same _ (by decide : Loc.field .SP_EL0 ∈ vectorMemoryReads))
  exact h

theorem readVectorState (i : Fin 32) (n : Nat) : ReadsRegs vectorMemoryReads (SimdReg.readV i n) :=
    by
  intro r r' same
  simp only [SimdReg.readV, SimdReg.agree_Z same i (vector_z i)]

private theorem descriptorAndSites_agree (op : MemOp) (nontemporal tagchecked : Bool)
    (seed : AccessDescriptor) (r r' : Regs) (same : Agree vectorMemoryReads r r') :
    accASIMD0 op nontemporal tagchecked seed r = accASIMD0 op nontemporal tagchecked seed r' ∧
      accVectorSites r = accVectorSites r' := by
  have feat := agree_features same (vector_access _ (by
      decide : Loc.field .FeatureImpl ∈ accessReads))
  have sm := agree_pstateField same .SM (vector_access _ (by decide : Loc.pstate .SM ∈ accessReads))
  change r.PSTATE.SM = r'.PSTATE.SM at sm
  have el := agree_pstateField same .EL (by decide : Loc.pstate .EL ∈ vectorMemoryReads)
  change r.PSTATE.EL = r'.PSTATE.EL at el
  have tr := congrArg (fun rs : Regs => rs.TSTATE) (same _ (by
      decide : Loc.field .TSTATE ∈ vectorMemoryReads))
  change r.TSTATE = r'.TSTATE at tr
  have bank (b : Bank_BitVec_64) (h : Loc.bBitVec_64 b ∈ vectorMemoryReads) :=
    vector_register64 same b h
  have scr := bank .SCR_EL3 (by decide)
  have hcr := bank .HCR_EL2 (by decide)
  have el2 : el2At r = el2At r' := (by simd_reads vector_access : ReadsRegs vectorMemoryReads el2At)
      _ _ same
  have host : hostAt r = hostAt r' := (by
      simd_reads vector_access : ReadsRegs vectorMemoryReads hostAt) _ _ same
  have sites2 : el2Sites r = el2Sites r' := by
    simp only [el2Sites, hasEL3, hasEL2, secureEL2, nonSecure, featureAt_congr feat,
      Register.SCR_EL3, Regs.ref_BitVec_64, scr] <;> rfl
  have hs : hostSites r = hostSites r' := by
      simp only [hostSites, hasEL3, featureAt_congr feat, sites2] <;> rfl
  have sec : security0 r = security0 r' := by
    simp only [security0, nseNS, effectiveSCR_EL3_NS, rmeEL3, Regime.haveEL, featureAt_congr feat,
      Register.SCR_EL3, Regs.ref_BitVec_64, scr] <;> rfl
  have secSites : security0Sites r = security0Sites r' := by
    simp only [security0Sites, hasEL3, Regime.haveEL, featureAt_congr feat] <;> rfl
  have mm2 : mpam2 r = mpam2 r' :=
    bank .MPAM2_EL2 (by decide)
  have mm3 : mpam3 r = mpam3 r' := by
    simp only [mpam3, mm2, Register._MPAM3_EL3, Regs.ref_BitVec_64, bank ._MPAM3_EL3 (by decide)]
        <;> rfl
  have mm1 : mpam1 r = mpam1 r' := by
    simp only [mpam1, Regime.haveEL, featureAt_congr feat, mm2, mm3, Register._MPAM1_EL1,
      Regs.ref_BitVec_64, bank ._MPAM1_EL1 (by decide)] <;> rfl
  have enabled : mpamEnabled r = mpamEnabled r' := by
    simp only [mpamEnabled, Regime.haveEL, featureAt_congr feat, mm3, mm2, mm1] <;> rfl
  have primary2 : usePrimaryEL2 r = usePrimaryEL2 r' := by
    simp only [usePrimaryEL2, mm2, mm3, enabled] <;> rfl
  have primary10 : usePrimaryEL10 r = usePrimaryEL10 r' := by
    simp only [usePrimaryEL10, mm2, mm3, enabled, el2] <;> rfl
  have primarySites : usePrimaryEL10Sites r = usePrimaryEL10Sites r' := by
    simp only [usePrimaryEL10Sites, mm3, enabled, sites2] <;> rfl
  have alternate (state : SecurityState) (part : PARTIDspaceType) :
      altSpace0 r state part = altSpace0 r' state part := by
    cases state <;> simp only [altSpace0, altSecure0, altRealm0, el2, host, primary2, primary10,
        mm3] <;> rfl
  have alternateSites (state : SecurityState) (part : PARTIDspaceType) :
      altSpace0Sites r state part = altSpace0Sites r' state part := by
    cases state <;> simp only [altSpace0Sites, altSecure0Sites, altRealm0Sites, sites2, el2, host,
        hs, primarySites] <;> rfl
  have idr : mpamidr r = mpamidr r' := bank .MPAMIDR_EL1 (by decide)
  have mhcr : mpamhcr r = mpamhcr r' := bank .MPAMHCR_EL2 (by decide)
  have mhcr2 : hcr2 r = hcr2 r' := hcr
  have pFirst : p0 r = p0 r' := by simp only [p0, sec] <;> rfl
  have pNext : p1 r = p1 r' := by
      simp only [p1, altOn, featureAt_congr feat, idr, sec, pFirst, alternate] <;> rfl
  have pLast : p2 r = p2 r' := by
      simp only [p2, forceOn, featureAt_congr feat, idr, mm3, sec, pNext] <;> rfl
  have pSites : p1Sites r = p1Sites r' := by
    simp only [p1Sites, altOn, featureAt_congr feat, idr, sec, pFirst, alternateSites] <;> rfl
  have effective : effEL r = effEL r' := by simp only [effEL, gstplk, el2, mhcr, mhcr2] <;> rfl
  have part (stream : Bool) (level : BitVec 2) : vectorPartidOf stream level r = vectorPartidOf
      stream level r' := by
    simp only [vectorPartidOf, partidOf, mm1, Register.MPAMSM_EL1, Register.MPAM0_EL1,
        Regs.ref_BitVec_64,
      bank .MPAMSM_EL1 (by decide), bank .MPAM0_EL1 (by decide)] <;> rfl
  have group (stream : Bool) (level : BitVec 2) : vectorPmgOf stream level r = vectorPmgOf stream
      level r' := by
    simp only [vectorPmgOf, pmgOf, mm1, Register.MPAMSM_EL1, Register.MPAM0_EL1, Regs.ref_BitVec_64,
      bank .MPAMSM_EL1 (by decide), bank .MPAM0_EL1 (by decide)] <;> rfl
  have vpm : vpmv r = vpmv r' := bank .MPAMVPMV_EL2 (by decide)
  have vindex (v : BitVec 16) : virtOf r v = virtOf r' v := by simp only [virtOf, idr] <;> rfl
  have valid (v : BitVec 16) : vbit r v = vbit r' v := by
    unfold vbit
    rw [vpm, vindex v] <;> rfl
  have vword (i : Int) : vpmwOf r i = vpmwOf r' i := by
    unfold vpmwOf
    split <;> simp only [Register.MPAMVPM0_EL2, Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2,
      Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2, Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2,
      Register.MPAMVPM7_EL2, Regs.ref_BitVec_64, bank .MPAMVPM0_EL2 (by decide),
      bank .MPAMVPM1_EL2 (by decide), bank .MPAMVPM2_EL2 (by decide), bank .MPAMVPM3_EL2 (by
          decide),
      bank .MPAMVPM4_EL2 (by decide), bank .MPAMVPM5_EL2 (by decide), bank .MPAMVPM6_EL2 (by
          decide),
      bank .MPAMVPM7_EL2 (by decide)] <;> rfl
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (vpmv r) 0])) =
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (vpmv r') 0])) :=
    congrArg (fun word : BitVec 64 => BitVec.setWidth 1 (BitVec.join1 [BitVec.access word 0])) vpm
  have mapping (v : BitVec 16) : mapV r v = mapV r' v := by
    simp only [mapV, valid, vword, vindex, bit0, idr, Register.MPAMVPM0_EL2, Regs.ref_BitVec_64,
      bank .MPAMVPM0_EL2 (by decide)] <;> rfl
  have mapSites (v : BitVec 16) : mapVSites r v = mapVSites r' v := by
      simp only [mapVSites, valid] <;> rfl
  have vtest (level : BitVec 2) : isVirtual level r = isVirtual level r' := by
    simp only [isVirtual, idr, el2, mhcr, mhcr2] <;> rfl
  have vSites : isVirtualSites r = isVirtualSites r' := by
      simp only [isVirtualSites, idr, sites2] <;> rfl
  have gen (stream : Bool) (level : BitVec 2) :
      genVectorPartid stream level r = genVectorPartid stream level r' := by
    simp only [genVectorPartid, part, idr, vtest, mapping] <;> rfl
  have genSites (stream : Bool) (level : BitVec 2) :
      genVectorPartidSites stream level r = genVectorPartidSites stream level r' := by
    simp only [genVectorPartidSites, part, idr, vtest, mapSites, sites2, vSites] <;> rfl
  have label (stream : Bool) (space : PARTIDspaceType) :
      genVectorMpam stream r space = genVectorMpam stream r' space := by
    simp only [genVectorMpam, effective, gen, genVectorPmg, group, idr] <;> rfl
  have labelSites (stream : Bool) : genVectorMpamSites stream r = genVectorMpamSites stream r' := by
    simp only [genVectorMpamSites, sites2, effective, genSites, gen, genPmgSites] <;> rfl
  have stream : streaming r = streaming r' := by
      simp only [streaming, sm, featureAt_congr feat] <;> rfl
  have mpam : mpamASIMD0 r = mpamASIMD0 r' := by
    simp only [mpamASIMD0, defaultFirst, sdefltOn, sdeflt, featureAt_congr feat, idr, mm3, sec,
      pFirst, pLast, enabled, label, stream] <;> rfl
  have mpamSites : mpamASIMD0Sites r = mpamASIMD0Sites r' := by
    simp only [mpamASIMD0Sites, defaultFirst, sdefltOn, sdeflt, featureAt_congr feat, idr, mm3, sec,
      pFirst, pSites, enabled, labelSites, stream, secSites] <;> rfl
  constructor
  · simp only [accASIMD0, el, sec, mpam, stream, tmeFlag, featureAt_congr feat, Register.TSTATE, tr]
      <;> rfl
  · simp only [accVectorSites, secSites, mpamSites] <;> rfl

theorem vector_descriptor_reads (op : MemOp) (nontemporal tagchecked : Bool)
    (k : AccessDescriptor → Prog) (tail : ∀ acc, (k acc).Reads vectorMemoryReads) :
    (accASIMDProg op nontemporal tagchecked k).Reads vectorMemoryReads := by
  refine .choose fun seed => .skip (fun a b h => ?_) (.peek (fun a b h => ?_) tail)
  · exact (descriptorAndSites_agree op nontemporal tagchecked seed _ _ h).2
  · exact (descriptorAndSites_agree op nontemporal tagchecked seed _ _ h).1

private theorem spAlign_reads {k : Prog} (tail : k.Reads vectorMemoryReads) :
    (spCheckProg k).Reads vectorMemoryReads := by
  have host : ReadsRegs vectorMemoryReads hostAt := by simd_reads vector_access
  have sites : ReadsRegs vectorMemoryReads hostSites := by
    intro a b agree
    have fp := agree_features agree (vector_access _ (by
        decide : Loc.field .FeatureImpl ∈ accessReads))
    have sc := vector_register64 agree .SCR_EL3 (by decide)
    simp only [hostSites, hasEL3, el2Sites, hasEL2, secureEL2, nonSecure, featureAt_congr fp,
      Register.SCR_EL3, Regs.ref_BitVec_64, sc] <;> rfl
  have bad : ReadsRegs vectorMemoryReads spBad := by
    intro r r' same
    simp only [spBad, sctlr0, host r r' same, vector_sp same, Register.SCTLR_EL1,
      Register.SCTLR_EL2, Regs.ref_BitVec_64,
      vector_register64 same .SCTLR_EL1 (by decide), vector_register64 same .SCTLR_EL2 (by decide)]
  refine .bump (.skip (fun a b agree => ?_) (testRegs_reads bad (.call (by intros; rfl) (fun _ =>
      tail)) tail))
  have feat := agree_features agree (vector_access _ (by
      decide : Loc.field .FeatureImpl ∈ accessReads))
  simp only [regime0Sites, hasEL3, featureAt_congr feat, sites a b agree] <;> rfl

theorem vectorBase_reads (rn : BitVec 5) (k : BitVec 64 → Prog) (tail : ∀ a, (k a).Reads
    vectorMemoryReads) :
    (baseProg rn k).Reads vectorMemoryReads := by
  unfold baseProg
  split
  · exact spAlign_reads (.peek (fun _ _ => vector_sp) tail)
  · refine .peek (fun r r' h => Forms.AddSubShift.rd64_agree rn ?_) tail
    intro l hl
    exact h l (by simp [vectorMemoryReads, hl])

theorem speSIMDFPTail_reads : speSIMDFPTail.Reads vectorMemoryReads := by
  refine .test (fun s s' same => ?_) (.setRegs (fun _ _ r r' _ same => ?_) .done) .done
  · have stable := congrArg (fun regs : Regs => regs.bank_Bool .SPESampleInFlight)
      (same _ (by decide : Loc.bBool .SPESampleInFlight ∈ vectorMemoryReads))
    exact stable
  · have stable := congrArg (fun regs : Regs => regs.bank_BitVec_8 .SPESampleSubclass)
      (same _ (by decide : Loc.bBitVec_8 .SPESampleSubclass ∈ vectorMemoryReads))
    change r.bank_BitVec_8 .SPESampleSubclass = r'.bank_BitVec_8 .SPESampleSubclass at stable
    intro l hl
    simp only [speFp, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;>
      simp [Loc.copy, speSIMDFP, speGPR, Register.SPESampleClass, Register.SPESampleSubclass,
        Register.SPESampleSubclassValid, Regs.ref_BitVec_2, Regs.ref_BitVec_8, Regs.ref_Bool,
        regmap_set_self, stable]

theorem storeVector_reads (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : (storeVector size rt address acc).Reads vectorMemoryReads :=
  .peek (readVectorState rt size.bits) (fun _ =>
      .call (by intros; rfl) (fun _ => speSIMDFPTail_reads))

theorem vectorWrite_reads (rt : Fin 32) {n : Nat} (v : BitVec n) :
    (SimdReg.writeV rt (fun _ => v)).Reads vectorMemoryReads := by
  refine SimdReg.writeV_reads rt (fun _ => v) vector_access ?_ ?_ (vector_z rt) (fun _ _ _ => rfl)
  all_goals
    intro l hl
    simp [vectorMemoryReads, VectorResult.reads, hl]

theorem loadVector_reads (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : (loadVector size rt address acc).Reads vectorMemoryReads :=
  .call (by intros; rfl) (fun v => Prog.thenProg_reads (vectorWrite_reads rt v) speSIMDFPTail_reads)

theorem vectorUnsignedPrefix_reads (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (tail : ∀ acc a, (k acc a).Reads vectorMemoryReads) :
    (vectorUnsignedPrefix op rn k).Reads vectorMemoryReads :=
  checkFpen_reads vector_access (.bump (.bump (vector_descriptor_reads _ _ _ _
    (fun acc => vectorBase_reads rn _ (tail acc)))))


end IsaWitness.Std.LdstKit
