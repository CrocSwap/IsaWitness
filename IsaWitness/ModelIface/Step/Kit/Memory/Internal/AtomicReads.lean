/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-!
# LOAD/STORE kit: shared read footprint (`ldstReads`) and `Prog.Reads` proofs

Provides `ldstReads : List Loc`
    (containing `btiReads`, all 31 GPRs, `SP_EL0`, `FeatureImpl`, `PSTATE.EL`,
`TSTATE`, `SPESampleInFlight`, `SCR_EL3`, `SCR`, `HCR_EL2`, `SCTLR_EL1`, `SCTLR_EL2`, and the MPAM
    control
registers) and `Prog.Reads ldstReads` lemmas for all Ordered, RCpc, LSE Atomic, and Exclusive
single-register
programs.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
    IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.FeatureGate
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.AtomicReads

theorem btiReads_sub_ldstReads : ∀ l ∈ BtiStep.btiReads, l ∈ ldstReads := fun _ hl =>
  List.mem_append_left _ (List.mem_append_left _ hl)

private theorem mem_tail {l : Loc}
    (h : l ∈ ([ .field .SP_EL0, .field .FeatureImpl, .field .TSTATE,
      .pstate .EL,
      .bBool .SPESampleInFlight,
      .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
      .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
      .bBitVec_64 .MPAM0_EL1, .bBitVec_64 ._MPAM1_EL1,
      .bBitVec_64 .MPAM2_EL2, .bBitVec_64 ._MPAM3_EL3,
      .bBitVec_64 .MPAMIDR_EL1, .bBitVec_64 .MPAMHCR_EL2,
      .bBitVec_64 .MPAMVPMV_EL2,
      .bBitVec_64 .MPAMVPM0_EL2, .bBitVec_64 .MPAMVPM1_EL2,
      .bBitVec_64 .MPAMVPM2_EL2, .bBitVec_64 .MPAMVPM3_EL2,
      .bBitVec_64 .MPAMVPM4_EL2, .bBitVec_64 .MPAMVPM5_EL2,
      .bBitVec_64 .MPAMVPM6_EL2, .bBitVec_64 .MPAMVPM7_EL2 ] : List Loc)) :
    l ∈ ldstReads :=
  List.mem_append_right _ h

private theorem gpr_mem_ldstReads (i : Fin 31) : Loc.gpr i ∈ ldstReads :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))

private theorem agree_TSTATE {r r' : Regs} (h : Agree ldstReads r r') : r.TSTATE = r'.TSTATE := by
  have := congrArg (fun q : Regs => q.TSTATE) (h (.field .TSTATE) (mem_tail (by decide)))
  simpa [Loc.copy] using this

private theorem agree_feat {r r' : Regs} (h : Agree ldstReads r r') (f : Feature) :
    featureAt r f = featureAt r' f :=
  IsaWitness.Std.FeatureGate.feature_agree f h (mem_tail (by decide))

private theorem agree_haveEL {r r' : Regs} (h : Agree ldstReads r r') (el : BitVec 2) :
    haveEL r el = haveEL r' el := by
  simp only [haveEL, agree_feat h]

private theorem agree_hasEL2 {r r' : Regs} (h : Agree ldstReads r r') :
    hasEL2 r = hasEL2 r' := by
  simp only [hasEL2, agree_feat h]

theorem agree_hasEL3 {r r' : Regs} (h : Agree ldstReads r r') :
    hasEL3 r = hasEL3 r' := by
  simp only [hasEL3, agree_feat h]

private theorem agree_haveAArch64 {r r' : Regs} (h : Agree ldstReads r r') :
    haveAArch64 r = haveAArch64 r' := by
  simp only [haveAArch64, agree_feat h]

private theorem agree_el2At {r r' : Regs} (h : Agree ldstReads r r') :
    el2At r = el2At r' := by
  have hscr3 := agree_b64 h .SCR_EL3 (mem_tail (by decide))
  simp [el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, agree_feat h,
    Register.SCR_EL3, Regs.ref_BitVec_64, hscr3]

private theorem agree_el2Sites {r r' : Regs} (h : Agree ldstReads r r') :
    el2Sites r = el2Sites r' := by
  have hscr3 := agree_b64 h .SCR_EL3 (mem_tail (by decide))
  simp [el2Sites, hasEL2, hasEL3, nonSecure, secureEL2, agree_feat h,
    Register.SCR_EL3, Regs.ref_BitVec_64, hscr3]

theorem agree_hostAt {r r' : Regs} (h : Agree ldstReads r r') :
    hostAt r = hostAt r' := by
  have hhcr := agree_b64 h .HCR_EL2 (mem_tail (by decide))
  simp [hostAt, hostBits, agree_feat h, agree_el2At h, Register.HCR_EL2, Regs.ref_BitVec_64, hhcr]

theorem agree_hostSites {r r' : Regs} (h : Agree ldstReads r r') :
    hostSites r = hostSites r' := by
  simp [hostSites, agree_feat h, agree_hasEL3 h, agree_el2Sites h]

private theorem agree_security0 {r r' : Regs} (h : Agree ldstReads r r') :
    security0 r = security0 r' := by
  have hscr3 := agree_b64 h .SCR_EL3 (mem_tail (by decide))
  simp [security0, nseNS, effectiveSCR_EL3_NS, rmeEL3, agree_haveEL h, agree_feat h,
    Register.SCR_EL3, Regs.ref_BitVec_64, hscr3]

private theorem agree_security0Sites {r r' : Regs} (h : Agree ldstReads r r') :
    security0Sites r = security0Sites r' := by
  simp [security0Sites, agree_haveEL h, agree_hasEL3 h, agree_feat h]

private theorem agree_mpam_basics {r r' : Regs} (h : Agree ldstReads r r') :
    mpam2 r = mpam2 r' ∧ mpam3 r = mpam3 r' ∧ mpam1 r = mpam1 r' ∧
    mpamidr r = mpamidr r' ∧ mpamhcr r = mpamhcr r' ∧ hcr2 r = hcr2 r' ∧ vpmv r = vpmv r' := by
  have hm1 := agree_b64 h ._MPAM1_EL1 (mem_tail (by decide))
  have hm2 := agree_b64 h .MPAM2_EL2 (mem_tail (by decide))
  have hm3 := agree_b64 h ._MPAM3_EL3 (mem_tail (by decide))
  have hmidr := agree_b64 h .MPAMIDR_EL1 (mem_tail (by decide))
  have hmhcr := agree_b64 h .MPAMHCR_EL2 (mem_tail (by decide))
  have hhcr := agree_b64 h .HCR_EL2 (mem_tail (by decide))
  have hvpmv := agree_b64 h .MPAMVPMV_EL2 (mem_tail (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mpam2, mpam3, mpam1, mpamidr, mpamhcr, hcr2, vpmv, agree_haveEL h,
      Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
      Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.HCR_EL2, Register.MPAMVPMV_EL2,
      Regs.ref_BitVec_64, hm1, hm2, hm3, hmidr, hmhcr, hhcr, hvpmv]

private theorem agree_mpamGPR0 {r r' : Regs} (h : Agree ldstReads r r') :
    mpamGPR0 r = mpamGPR0 r' := by
  obtain ⟨hm2, hm3, hm1, hmidr, hmhcr, hhcr, hvpmv⟩ := agree_mpam_basics h
  have hm0 := agree_b64 h .MPAM0_EL1 (mem_tail (by decide))
  have hv0 := agree_b64 h .MPAMVPM0_EL2 (mem_tail (by decide))
  have hv1 := agree_b64 h .MPAMVPM1_EL2 (mem_tail (by decide))
  have hv2 := agree_b64 h .MPAMVPM2_EL2 (mem_tail (by decide))
  have hv3 := agree_b64 h .MPAMVPM3_EL2 (mem_tail (by decide))
  have hv4 := agree_b64 h .MPAMVPM4_EL2 (mem_tail (by decide))
  have hv5 := agree_b64 h .MPAMVPM5_EL2 (mem_tail (by decide))
  have hv6 := agree_b64 h .MPAMVPM6_EL2 (mem_tail (by decide))
  have hv7 := agree_b64 h .MPAMVPM7_EL2 (mem_tail (by decide))
  have hpart : ∀ el, partidOf el r = partidOf el r' := fun el => by
    simp [partidOf, hm1, Register.MPAM0_EL1, Regs.ref_BitVec_64, hm0]
  have hpmg : ∀ el, pmgOf el r = pmgOf el r' := fun el => by
    simp [pmgOf, hm1, Register.MPAM0_EL1, Regs.ref_BitVec_64, hm0]
  have hen : mpamEnabled r = mpamEnabled r' := by
    simp [mpamEnabled, hm1, hm2, hm3, agree_haveEL h, agree_el2At h, agree_hostAt h]
  have hup2 : usePrimaryEL2 r = usePrimaryEL2 r' := by
    simp [usePrimaryEL2, hen, hm2, hm3]
  have hup10 : usePrimaryEL10 r = usePrimaryEL10 r' := by
    simp [usePrimaryEL10, hen, hm2, hm3, agree_el2At h]
  have halt : ∀ sec p, altSpace0 r sec p = altSpace0 r' sec p := fun sec p => by
    simp [altSpace0, altSecure0, altRealm0, hup2, hup10, agree_hostAt h, agree_haveEL h,
          agree_feat h, agree_el2At h, hm3]
  have hvis : ∀ el, isVirtual el r = isVirtual el r' := fun el => by
    simp [isVirtual, hmidr, hmhcr, hhcr, agree_haveEL h, agree_el2At h, agree_hostAt h]
  have hvirt : ∀ v, virtOf r v = virtOf r' v := fun v => by
    unfold virtOf; rw [hmidr]
  have hvpmw : ∀ vp, vpmwOf r vp = vpmwOf r' vp := fun vp => by
    unfold vpmwOf
    simp only [Register.MPAMVPM0_EL2, Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2,
               Register.MPAMVPM3_EL2,
      Register.MPAMVPM4_EL2, Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2,
      Regs.ref_BitVec_64, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  have hvbit : ∀ v, vbit r v = vbit r' v := fun v => by
    unfold vbit; rw [hvpmv, hvirt]
  have hmapv : ∀ v, mapV r v = mapV r' v := fun v => by
    unfold mapV; dsimp only
    rw [hvbit, hvirt, hvpmw, hvpmv, hmidr]
    simp only [Register.MPAMVPM0_EL2, Regs.ref_BitVec_64, hv0]; rfl
  have hgp : ∀ el, genPartid el r = genPartid el r' := fun el => by
    simp [genPartid, hpart, hmidr, hvis, hmapv]
  have hgpmg : ∀ el perr, genPmg el perr r = genPmg el perr r' := fun el perr => by
    simp [genPmg, hpmg, hmidr]
  have heff : effEL r = effEL r' := by
    simp [effEL, gstplk, agree_el2At h, hmhcr, hhcr]
  have hgm : ∀ p, genMpam0 r p = genMpam0 r' p := fun p => by
    simp [genMpam0, heff, hgp, hgpmg]
  simp [mpamGPR0, defaultFirst, p0, p1, p2, altOn, forceOn, sdefltOn, sdeflt,
    hen, halt, hgm, hm3, hmidr, agree_feat h, agree_security0 h]

private theorem agree_mpamGPR0Sites {r r' : Regs} (h : Agree ldstReads r r') :
    mpamGPR0Sites r = mpamGPR0Sites r' := by
  obtain ⟨hm2, hm3, hm1, hmidr, hmhcr, hhcr, hvpmv⟩ := agree_mpam_basics h
  have hm0 := agree_b64 h .MPAM0_EL1 (mem_tail (by decide))
  have hpart : ∀ el, partidOf el r = partidOf el r' := fun el => by
    simp [partidOf, hm1, Register.MPAM0_EL1, Regs.ref_BitVec_64, hm0]
  have hen : mpamEnabled r = mpamEnabled r' := by
    simp [mpamEnabled, hm1, hm2, hm3, agree_haveEL h, agree_el2At h, agree_hostAt h]
  have hup10s : usePrimaryEL10Sites r = usePrimaryEL10Sites r' := by
    simp [usePrimaryEL10Sites, hen, hm3, agree_el2Sites h]
  have halts : ∀ sec p, altSpace0Sites r sec p = altSpace0Sites r' sec p := fun sec p => by
    cases sec <;> simp
        [altSpace0Sites, altSecure0Sites, altRealm0Sites, hup10s, hen, agree_hostAt h, agree_hostSites h, agree_haveEL h, agree_feat h, agree_el2At h, agree_el2Sites h, hm3]
  have hvis : ∀ el, isVirtual el r = isVirtual el r' := fun el => by
    simp [isVirtual, hmidr, hmhcr, hhcr, agree_haveEL h, agree_el2At h, agree_hostAt h]
  have hviss : isVirtualSites r = isVirtualSites r' := by
    simp [isVirtualSites, agree_haveEL h, agree_el2At h, agree_el2Sites h, agree_hostAt h,
          agree_hostSites h,
      hmidr, hmhcr, hhcr]
  have hmapvs : ∀ v, mapVSites r v = mapVSites r' v := fun v => by
    unfold mapVSites vbit virtOf; rw [hmidr, hvpmv]
  have hmapv : ∀ v, mapV r v = mapV r' v := fun v => by
    have hv0 := agree_b64 h .MPAMVPM0_EL2 (mem_tail (by decide))
    have hv1 := agree_b64 h .MPAMVPM1_EL2 (mem_tail (by decide))
    have hv2 := agree_b64 h .MPAMVPM2_EL2 (mem_tail (by decide))
    have hv3 := agree_b64 h .MPAMVPM3_EL2 (mem_tail (by decide))
    have hv4 := agree_b64 h .MPAMVPM4_EL2 (mem_tail (by decide))
    have hv5 := agree_b64 h .MPAMVPM5_EL2 (mem_tail (by decide))
    have hv6 := agree_b64 h .MPAMVPM6_EL2 (mem_tail (by decide))
    have hv7 := agree_b64 h .MPAMVPM7_EL2 (mem_tail (by decide))
    have hvirt : ∀ v, virtOf r v = virtOf r' v := fun v => by unfold virtOf; rw [hmidr]
    have hvpmw : ∀ vp, vpmwOf r vp = vpmwOf r' vp := fun vp => by
      unfold vpmwOf
      simp only [Register.MPAMVPM0_EL2, Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2,
                 Register.MPAMVPM3_EL2,
        Register.MPAMVPM4_EL2, Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2,
        Regs.ref_BitVec_64, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
    have hvbit : ∀ v, vbit r v = vbit r' v := fun v => by unfold vbit; rw [hvpmv, hvirt]
    unfold mapV; dsimp only
    rw [hvbit, hvirt, hvpmw, hvpmv, hmidr]
    simp only [Register.MPAMVPM0_EL2, Regs.ref_BitVec_64, hv0]; rfl
  have hgp : ∀ el, genPartid el r = genPartid el r' := fun el => by
    simp [genPartid, hpart, hmidr, hvis, hmapv]
  have hgps : ∀ el, genPartidSites el r = genPartidSites el r' := fun el => by
    simp [genPartidSites, agree_el2Sites h, hpart, hmidr, hviss, hvis, hmapvs]
  have hgpmgs : ∀ perr, genPmgSites perr r = genPmgSites perr r' := fun perr => by
    simp [genPmgSites, agree_el2Sites h]
  have heff : effEL r = effEL r' := by
    simp [effEL, gstplk, agree_el2At h, hmhcr, hhcr]
  have hgms : genMpam0Sites r = genMpam0Sites r' := by
    simp [genMpam0Sites, agree_el2Sites h, heff, hgp, hgps, hgpmgs]
  simp [mpamGPR0Sites, defaultFirst, p0, p1Sites, altOn, sdefltOn, sdeflt,
    hen, halts, hgms, hm3, hmidr, agree_feat h, agree_security0 h, agree_security0Sites h]

private theorem agree_accSites {r r' : Regs} (h : Agree ldstReads r r') :
    accSites r = accSites r' := by
  simp only [accSites, agree_security0Sites h, agree_mpamGPR0Sites h]

private theorem agree_tmeFlag {r r' : Regs} (h : Agree ldstReads r r') :
    tmeFlag r = tmeFlag r' := by
  simp [tmeFlag, agree_feat h, Register.TSTATE, agree_TSTATE h]

private theorem agree_el {r r' : Regs} (h : Agree ldstReads r r') :
    r.PSTATE.EL = r'.PSTATE.EL :=
  agree_pstateField h .EL (mem_tail (by decide))

theorem accDescProg_reads {f : AccessDescriptor → Regs → AccessDescriptor}
    (hf : ∀ D r r', Agree ldstReads r r' → f D r = f D r')
    {k : AccessDescriptor → Prog} (hk : ∀ acc, (k acc).Reads ldstReads) :
    (accDescProg f k).Reads ldstReads :=
  .choose fun D => .skip (fun _ _ h => agree_accSites h) <|
    .peek (fun _ _ h => hf D _ _ h) hk

theorem accAcqRelProg_reads (memop : MemOp) (tagchecked : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ acc, (k acc).Reads ldstReads) :
    (accAcqRelProg memop tagchecked k).Reads ldstReads :=
  accDescProg_reads (fun D _ _ h => by
    unfold accAcqRel0 newAccDescGPR0; rw
        [agree_el h, agree_security0 h, agree_mpamGPR0 h, agree_tmeFlag h]) hk

theorem accLORProg_reads (memop : MemOp) (tagchecked : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ acc, (k acc).Reads ldstReads) :
    (accLORProg memop tagchecked k).Reads ldstReads :=
  accDescProg_reads (fun D _ _ h => by
    unfold accLOR0 newAccDescGPR0; rw
        [agree_el h, agree_security0 h, agree_mpamGPR0 h, agree_tmeFlag h]) hk

theorem accLDAcqPCProg_reads (tagchecked : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ acc, (k acc).Reads ldstReads) :
    (accLDAcqPCProg tagchecked k).Reads ldstReads :=
  accDescProg_reads (fun D _ _ h => by
    unfold accLDAcqPC0 newAccDescGPR0; rw
        [agree_el h, agree_security0 h, agree_mpamGPR0 h, agree_tmeFlag h]) hk

theorem accAtomicOpProg_reads (modop : MemAtomicOp) (acquire release tagchecked : Bool)
    {k : AccessDescriptor → Prog} (hk : ∀ acc, (k acc).Reads ldstReads) :
    (accAtomicOpProg modop acquire release tagchecked k).Reads ldstReads :=
  accDescProg_reads (fun D _ _ h => by
    unfold accAtomicOp0 newAccDescGPR0; rw
        [agree_el h, agree_security0 h, agree_mpamGPR0 h, agree_tmeFlag h]) hk

theorem accExLDSTProg_reads (memop : MemOp) (acqrel tagchecked : Bool)
    {k : AccessDescriptor → Prog} (hk : ∀ acc, (k acc).Reads ldstReads) :
    (accExLDSTProg memop acqrel tagchecked k).Reads ldstReads :=
  accDescProg_reads (fun D _ _ h => by
    unfold accExLDST0 newAccDescGPR0; rw
        [agree_el h, agree_security0 h, agree_mpamGPR0 h, agree_tmeFlag h]) hk

theorem spCheckProg_reads {k : Prog} (hk : k.Reads ldstReads) :
    (spCheckProg k).Reads ldstReads := by
  unfold spCheckProg
  refine .bump <| .skip (fun r r' h => by simp [regime0Sites, agree_hasEL3 h, agree_hostSites h]) <|
    .test (fun s s' h => ?_) (.call (fun _ _ _ => rfl) fun _ => hk) hk
  have hs1 := agree_b64 h .SCTLR_EL1 (mem_tail (by decide))
  have hs2 := agree_b64 h .SCTLR_EL2 (mem_tail (by decide))
  have hsp := agree_SP_EL0 h (mem_tail (by decide))
  simp [spBad, sctlr0, agree_hostAt h, Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64,
        hs1, hs2, hsp]

private theorem agree_gpr_getD {r r' : Regs} (h : Agree ldstReads r r') (R : BitVec 5)
    (hne : R.toNat ≠ 31) :
    (r.gpr[R.toNat]?).getD 0 = (r'.gpr[R.toNat]?).getD 0 := by
  have hlt : R.toNat < 31 := by have := R.isLt; omega
  have hg := agree_gpr h ⟨R.toNat, hlt⟩ (gpr_mem_ldstReads ⟨R.toNat, hlt⟩)
  have hr1 : r.gpr[R.toNat]? = some r.gpr[R.toNat] := Vector.getElem?_eq_getElem hlt
  have hr2 : r'.gpr[R.toNat]? = some r'.gpr[R.toNat] := Vector.getElem?_eq_getElem hlt
  rw [hr1, hr2]; exact congrArg (fun x => (some x).getD 0) hg

theorem baseProg_reads (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ a, (k a).Reads ldstReads) :
    (baseProg Rn k).Reads ldstReads := by
  unfold baseProg
  by_cases hn : Rn.toNat = 31
  · simp only [hn, ↓reduceIte]
    exact spCheckProg_reads (.peek (fun _ _ h => agree_SP_EL0 h (mem_tail (by decide))) hk)
  · simp only [hn, ↓reduceIte]
    exact .peek (fun _ _ h => by unfold rd64; simp only [hn, ↓reduceIte, agree_gpr_getD h Rn hn]) hk

theorem exclBaseProg_reads (Rn : BitVec 5) (rn_unknown : Bool) {k : BitVec 64 → Prog}
    (hk : ∀ a, (k a).Reads ldstReads) :
    (exclBaseProg Rn rn_unknown k).Reads ldstReads := by
  unfold exclBaseProg
  split
  · exact baseProg_reads Rn hk
  · split
    · exact .choose hk
    · exact baseProg_reads Rn hk

theorem storeData_agree (dsz : Nat) (Rt : BitVec 5) {r r' : Regs} (h : Agree ldstReads r r') :
    storeData dsz Rt r = storeData dsz Rt r' := by
  by_cases ht : Rt.toNat = 31
  · simp [storeData, ht]
  · simp only [storeData, ht, ↓reduceIte, agree_gpr_getD h Rt ht]

theorem setX_reads (Rt : BitVec 5) (v : BitVec 64) {k : Prog} (hk : k.Reads ldstReads) :
    (setX Rt v k).Reads ldstReads :=
  .setRegs (fun _ _ r r' _ _ => by
    intro l hl
    unfold xFp at hl
    split at hl
    · rename_i hlt
      simp only [List.mem_singleton] at hl; subst hl
      have hne : Rt.toNat ≠ 31 := by omega
      simp only [writeX64, hne, ↓reduceIte, Loc.copy]
      congr 1
      ext i hi
      simp only [Vector.getElem_set, Vector.getElem_setIfInBounds, hlt, ↓reduceDIte]
      split <;> simp_all
    · cases hl) hk

theorem speExtendedTail_reads (ar excl at' : BitVec 1) (isLoad : Bool) :
    (speExtendedTail ar excl at' isLoad).Reads ldstReads :=
  .test (fun _ _ h => agree_bBool h .SPESampleInFlight (mem_tail (by decide)))
    (.call (fun _ _ _ => rfl) fun _ => .done) .done

theorem speSetDataVATail_reads (addr : BitVec 64) {k : Prog} (hk : k.Reads ldstReads) :
    (speSetDataVATail addr k).Reads ldstReads :=
  .test (fun _ _ h => agree_bBool h .SPESampleInFlight (mem_tail (by decide)))
    (.call (fun _ _ _ => rfl) fun _ => hk) hk

/-! ## Concrete `Prog.Reads ldstReads` theorems for all families -/

theorem orderedLoadProg_reads (dsz regsize : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) :
    (orderedLoadProg dsz regsize limitedordered Rn Rt).Reads ldstReads := by
  unfold orderedLoadProg
  refine .bump <| .bump <| .bump ?_
  cases limitedordered
  · exact accAcqRelProg_reads _ _ fun _ => baseProg_reads Rn fun _ =>
      .call (fun _ _ _ => rfl) fun _ => setX_reads Rt _ (speExtendedTail_reads _ _ _ _)
  · exact accLORProg_reads _ _ fun _ => baseProg_reads Rn fun _ =>
      .call (fun _ _ _ => rfl) fun _ => setX_reads Rt _ (speExtendedTail_reads _ _ _ _)

theorem orderedStoreProg_reads (dsz : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int)
    :
    (orderedStoreProg dsz limitedordered Rn Rt offset).Reads ldstReads := by
  unfold orderedStoreProg
  refine .bump <| .bump <| .bump ?_
  cases limitedordered
  · exact accAcqRelProg_reads _ _ fun _ => baseProg_reads Rn fun _ =>
      .peek (fun _ _ h => storeData_agree dsz Rt h) fun _ =>
        .call (fun _ _ _ => rfl) fun _ => speExtendedTail_reads _ _ _ _
  · exact accLORProg_reads _ _ fun _ => baseProg_reads Rn fun _ =>
      .peek (fun _ _ h => storeData_agree dsz Rt h) fun _ =>
        .call (fun _ _ _ => rfl) fun _ => speExtendedTail_reads _ _ _ _

theorem rcpcLoadProg_reads (dsz regsize : Nat) (Rn Rt : BitVec 5) :
    (rcpcLoadProg dsz regsize Rn Rt).Reads ldstReads :=
  .bump <| accLDAcqPCProg_reads _ fun _ => baseProg_reads Rn fun _ =>
    .call (fun _ _ _ => rfl) fun _ => setX_reads Rt _ (speExtendedTail_reads _ _ _ _)

theorem casSingleProg_reads (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) :
    (casSingleProg acquire release dsz regsize Rn Rs Rt).Reads ldstReads :=
  .bump <| accAtomicOpProg_reads _ _ _ _ fun _ =>
    .peek (fun _ _ h => storeData_agree dsz Rs h) fun _ =>
    .peek (fun _ _ h => storeData_agree dsz Rt h) fun _ =>
    baseProg_reads Rn fun _ =>
      .call (fun _ _ _ => rfl) fun _ => setX_reads Rs _ (speExtendedTail_reads _ _ _ _)

theorem atomicLdProg_reads (acquire release isLoad : Bool) (op : MemAtomicOp) (dsz regsize : Nat)
    (Rn Rs Rt : BitVec 5) :
    (atomicLdProg acquire release isLoad op dsz regsize Rn Rs Rt).Reads ldstReads :=
  .bump <| accAtomicOpProg_reads _ _ _ _ fun _ =>
    .peek (fun _ _ h => storeData_agree dsz Rs h) fun _ =>
    baseProg_reads Rn fun _ =>
    .choose fun _ =>
    .call (fun _ _ _ => rfl) fun _ => by
      split
      · exact setX_reads Rt _ (speExtendedTail_reads _ _ _ _)
      · exact speExtendedTail_reads _ _ _ _

theorem swpSingleProg_reads (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) :
    (swpSingleProg acquire release dsz regsize Rn Rs Rt).Reads ldstReads :=
  .bump <| accAtomicOpProg_reads _ _ _ _ fun _ =>
    baseProg_reads Rn fun _ =>
    .peek (fun _ _ h => storeData_agree dsz Rs h) fun _ =>
    .choose fun _ =>
    .call (fun _ _ _ => rfl) fun _ => setX_reads Rt _ (speExtendedTail_reads _ _ _ _)

theorem exclLoadSingleProg_reads (acqrel : Bool) (dsz regsize : Nat) (Rn Rt : BitVec 5) :
    (exclLoadSingleProg acqrel dsz regsize Rn Rt).Reads ldstReads :=
  .bump <| .bump <| accExLDSTProg_reads _ _ _ fun _ =>
    baseProg_reads Rn fun _ =>
    .call (fun _ _ _ => rfl) fun _ =>
    .call (fun _ _ _ => rfl) fun _ => setX_reads Rt _ (speExtendedTail_reads _ _ _ _)

theorem exclStoreSingleProg_reads (acqrel : Bool) (dsz : Nat) (rn_unknown rt_unknown : Bool)
    (Rn Rs Rt : BitVec 5) :
    (exclStoreSingleProg acqrel dsz rn_unknown rt_unknown Rn Rs Rt).Reads ldstReads := by
  unfold exclStoreSingleProg
  refine .bump <| .bump <| accExLDSTProg_reads _ _ _ fun acc =>
    exclBaseProg_reads Rn rn_unknown fun addr => ?_
  have hk : ∀ d : BitVec dsz,
      (Prog.call (fun _ => .mem (.exclusivePass addr (dbytes dsz))) fun pass =>
        if pass then
          .call (fun _ => .mem (.write addr (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
          .choose 2887 (.bits 1) fun status =>
            setX Rs (Sail.BitVec.zeroExtend status 64)
              (speExtendedTail (if acqrel then 1#1 else 0#1) 1#1 0#1 false)
        else
          speSetDataVATail addr
            (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
              (speExtendedTail (if acqrel then 1#1 else 0#1) 1#1 0#1 false))).Reads ldstReads := fun
              _ =>
    .call (fun _ _ _ => rfl) fun pass => by
      cases pass
      · exact speSetDataVATail_reads addr (setX_reads Rs _ (speExtendedTail_reads _ _ _ _))
      · exact .call (fun _ _ _ => rfl) fun _ => .choose fun _ =>
          setX_reads Rs _ (speExtendedTail_reads _ _ _ _)
  cases rt_unknown
  · exact .peek (fun _ _ h => storeData_agree dsz Rt h) hk
  · exact .choose hk


end IsaWitness.Std.LdstKit.AtomicReads

/-! ## Shared decode-binding helpers -/

namespace IsaWitness.Std.LdstKit.AtomicReads

theorem bit_join1_eq_one {w : BitVec 32} (i : Nat) (hi : i < 32) (h : w.extractLsb' i 1 = 1#1) :
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access w i]) = 1#1 := by
  have h1 : w.getLsbD i = true := by
    have := congrArg (fun v : BitVec 1 => v.getLsbD 0) h
    simpa [BitVec.getLsbD_extractLsb'] using this
  have h2 : w[i]! = true := by
    simpa [getElem!, decidableGetElem?, hi] using h1
  simp only [BitVec.access, BitVec.join1]
  rw [h2]; rfl

theorem int_bne31 (n : Nat) : ((n : Int) != 31) = (n != 31) := by
  rw [bne, bne]; congr 1
  exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)

end IsaWitness.Std.LdstKit.AtomicReads

theorem IsaWitness.Std.LdstKit.AtomicReads.ldstTopOfMask {word mask value : BitVec 32}
    (h : word &&& mask = value)
    (hm : mask &&& IsaWitness.Std.Decode.LdstRouting.topMask =
     IsaWitness.Std.Decode.LdstRouting.topMask)
    (hv : value &&& IsaWitness.Std.Decode.LdstRouting.topMask =
     IsaWitness.Std.Decode.LdstRouting.topValue) :
    word &&& IsaWitness.Std.Decode.LdstRouting.topMask = IsaWitness.Std.Decode.LdstRouting.topValue
        :=
      by
  calc word &&& IsaWitness.Std.Decode.LdstRouting.topMask
      = word &&& (mask &&& IsaWitness.Std.Decode.LdstRouting.topMask) := by rw [hm]
    _ = (word &&& mask) &&& IsaWitness.Std.Decode.LdstRouting.topMask := by rw [BitVec.and_assoc]
    _ = value &&& IsaWitness.Std.Decode.LdstRouting.topMask := by rw [h]
    _ = IsaWitness.Std.Decode.LdstRouting.topValue := hv
