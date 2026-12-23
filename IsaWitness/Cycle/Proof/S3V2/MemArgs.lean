/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.RestoreCompose
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Security
public import IsaWitness.Arch.Interface.Facts
import IsaWitness.Base.Tools.HostRegime

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- D903: closes `S3V2Top.Leaves.writePQ_of` (v10 `S3GapStoreArgs.writePQ_of`). -/
theorem writePQ_of : S3V2F.writePQ_of := by
  intro u va n acc pair v W sX hI hQ
  unfold PartTakenQ at hQ
  obtain ⟨hN, hEl, hSs, hTy, hTx, rest⟩ := hQ
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hEl0 : acc.el = EL0 := hEl.elim (·.trans hStep.user.el0) id
  have hNs : acc.ss = SecurityState.SS_NonSecure := hSs.elim (fun h => by
    rw [h]; unfold Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rfl) id
  have hTx0 : acc.transactional = false := hTx.elim (fun h => by
    rw [h]; simp [Mem.tmeFlag, hI.1.1.2.1.1.2.1]) id
  exact ⟨hN, hEl0, hNs, hTy, hTx0, rest⟩

theorem takenInv_walkBacked'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {sX u : State} (hB : DataMemoryBacked sX) (hTI : Cycle.TakenInv sX u)
    {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt u va = some c) (hcfgEq : Translate.cfgAt u va = Translate.cfgAt sX va)
    {a : Translate.Access} (hf : a.fetch = false) :
    ∀ d ∈ (Translate.translate c (Translate.memOf u) a va).reads,
      ∀ i < 8, BackedRam u (d + i) := by
  have hcfgX : Translate.cfgAt sX va = some c := hcfgEq.symm.trans hcfg
  have ⟨hReads, _⟩ := takenInv_translate' hTI hcfgX a
  intro d hd i hi
  rw [hReads] at hd
  have hb := hB.walkBacked va c hcfgX a hf d hd i hi
  exact ⟨takenInv_dom' hTI _ hb.1, hb.2⟩

private theorem s1Enabled_asimd_eq_gpr' {r : Regime} (hv1 : Translate.isV1Regime r = true)
    (u : State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_ASIMD) u =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

theorem inScope_of_execInvW'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (va : BitVec 64) (acc : AccessDescriptor)
    (hEl0 : acc.el = EL0) (hNs : acc.ss = SecurityState.SS_NonSecure)
    (hKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hPlain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) :
    ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  have hCfgEq : Translate.cfgAt u va = Translate.cfgAt sX va := hI.1.1.2.2.2.2.1 va
  obtain ⟨c, hcX⟩ := Option.isSome_iff_exists.mp (hB.cfg va)
  have hcU : Translate.cfgAt u va = some c := hCfgEq.trans hcX
  obtain ⟨_, hFacts⟩ := hTF.cfgAt_facts hcU
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hSec0 : security0 u.regs = .SS_NonSecure := by
    unfold security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rfl
  have hCurSS : Translate.runVal (CurrentSecurityState ()) u = some acc.ss := by
    rw [hNs]
    have hcur := hSec.securityStateAtEL0_run u hStep.user.noAArch32Above hStep.user.securityEncoding
    have hEl0U : u.regs.PSTATE.EL = EL0 := hStep.user.el0
    unfold Translate.runVal CurrentSecurityState
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, hEl0U, hcur, hSec0]
  have hS1 : Translate.runVal (AArch64_S1Enabled c.regime acc.acctype) u = some true := by
    rcases hKind with hGpr | hAsimd
    · rw [hGpr]; exact hFacts.s1
    · rw [hAsimd, s1Enabled_asimd_eq_gpr' hFacts.v1 u]; exact hFacts.s1
  have hFetchFalse : (Translate.accessOf acc true).fetch = false := by
    unfold Translate.accessOf
    rcases hKind with h | h <;> rw [h] <;> rfl
  refine ⟨c, {
    cfg := hcU, el0 := hEl0, nonsecure := hNs
    kind := by rcases hKind with h | h; exact .inl h; exact .inr (.inr h)
    plain := hPlain, s1on := hS1
    execEL0 := hStep.user.el0, aarch64 := hStep.user.aarch64
    aa64el0 := hStep.user.aa64el0, noA32 := hStep.user.noAArch32Above
    curSS := hCurSS, noSPE := hStep.off.speIdle
    debugQuiet := hMH.el0_scope_debug hStep.user hStep.off hNonSec.1 hSec0
    descMem := by
      intro a ha i hi
      have hbr := takenInv_walkBacked' hB hI.1.1.2.2.2.2.2 hcU hCfgEq hFetchFalse a ha i hi
      have hm := hbr.2
      unfold Translate.isMMIO at hm
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
      exact ⟨hbr.1, hm.1, hm.2⟩
  }⟩

theorem execInvW_featureImpl_eq' {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    u.regs.FeatureImpl = sX.regs.FeatureImpl := by
  have h := hI.1.2 (.field .FeatureImpl) (by decide)
  have h2 := congrArg Regs.FeatureImpl h
  simpa [Loc.copy] using h2.symm

theorem execInvW_entry_b64' {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    (r : Bank_BitVec_64) (hr : Loc.bBitVec_64 r ∈ Iesb.entryReadLocs) :
    u.regs.bank_BitVec_64 r = sX.regs.bank_BitVec_64 r := by
  have h := congrFun (congrArg Regs.bank_BitVec_64 (hI.1.2 (.bBitVec_64 r) hr)) r
  simpa [Loc.copy, RegMap.set] using h.symm

theorem memPremises_of_execInvW'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (hM : Mem.Store.MemPremises sX) : Mem.Store.MemPremises u := by
  have hFI := execInvW_featureImpl_eq' hI
  have hFeat : ∀ f, featureAt u.regs f = featureAt sX.regs f := fun f => by
    unfold featureAt; rw [hFI]
  have hELU : u.regs.PSTATE.EL = 0#2 := hI.1.1.1.1.user.el0
  have hNo32U : noAArch32Above u.regs := hI.1.1.1.1.user.noAArch32Above
  have hELX : sX.regs.PSTATE.EL = 0#2 := by
    have h := congrArg (fun r : Regs => r.PSTATE.EL) (hI.1.2 (.pstate .EL) (by decide))
    simpa only [Loc.copy, PField.get, PField.set, hELU] using h
  have hNo32X : noAArch32Above sX.regs := by
    simp only [noAArch32Above, featureAt, ← hFI]; exact hNo32U
  obtain ⟨c, hcX⟩ := Option.isSome_iff_exists.mp (hB.cfg 0#64)
  have hcU : Translate.cfgAt u 0#64 = some c := (hI.1.1.2.2.2.2.1 0#64).trans hcX
  obtain ⟨_, hFX⟩ := hTF.cfgAt_facts hcX
  obtain ⟨_, hFU⟩ := hTF.cfgAt_facts hcU
  have hAlEq : Translate.runVal (AlignmentEnforced ()) u =
      Translate.runVal (AlignmentEnforced ()) sX := by
    rw [hMH.alignmentEnforced_of_regime hELU hNo32U hFU.v1 hFU.regime,
        hMH.alignmentEnforced_of_regime hELX hNo32X hFX.v1 hFX.regime]
    have hS1 := execInvW_entry_b64' hI .SCTLR_EL1 (by decide)
    have hS2 := execInvW_entry_b64' hI .SCTLR_EL2 (by decide)
    simp only [Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, hS1, hS2]
  exact {
    lse2 := (hFeat .FEAT_LSE2).trans hM.lse2
    noMTE2 := (hFeat .FEAT_MTE2).trans hM.noMTE2
    noAlignCheck := hAlEq.trans hM.noAlignCheck }

private theorem copy_comm_mon (k : Loc) (hk : k ≠ .bBool .__ExclusiveMonitorSet) (a r : Regs) :
    k.copy a (Register.__ExclusiveMonitorSet.set true r) =
      Register.__ExclusiveMonitorSet.set true (k.copy a r) := by
  cases k with
  | bBool b =>
    have hb : b ≠ .__ExclusiveMonitorSet := fun e => hk (e ▸ rfl)
    simp only [Loc.copy, Register.__ExclusiveMonitorSet, Regs.ref_Bool]
    congr 1; funext x
    by_cases h1 : x = .__ExclusiveMonitorSet
    · subst h1; simp [RegMap.set, hb.symm]
    · by_cases h2 : x = b
      · subst h2; simp [RegMap.set, h1]
      · simp [RegMap.set, h1, h2]
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | _ => rfl

private theorem copy_absorb_mon (a r : Regs) :
    (Loc.bBool .__ExclusiveMonitorSet).copy a (Register.__ExclusiveMonitorSet.set true r) =
      (Loc.bBool .__ExclusiveMonitorSet).copy a r := by
  simp only [Loc.copy, Register.__ExclusiveMonitorSet, Regs.ref_Bool]
  congr 1; funext x
  by_cases hx : x = .__ExclusiveMonitorSet
  · subst hx; simp [RegMap.set]
  · simp [RegMap.set, hx]

theorem execInvW_setExclusiveMonitor'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {W : Footprint} {sX u : State}
    (hWd : W.Pairwise Exception.Disj) (hMon : Loc.bBool .__ExclusiveMonitorSet ∈ W)
    (hI : ExecInvW W sX u) :
    ExecInvW W sX (Mem.ExclusiveMonitor.monitorSetState u) := by
  have h1' : CycleExecReady (Mem.ExclusiveMonitor.monitorSetState u) :=
    hMH.monitorSet_ready hI.1.1.1
  have h2' : ExecFrame (Mem.ExclusiveMonitor.monitorSetState u).regs := hI.1.1.2.1
  have h3' : KernelMaintainedCfg (Mem.ExclusiveMonitor.monitorSetState u).regs := by
    have hK := hI.1.1.2.2.1
    refine ⟨?_, hK.edscrNonDebug, hK.mair.congr rfl rfl rfl rfl rfl rfl, hK.e0pd1⟩
    intro a hmem
    have hne : ∀ v, a ≠ .sysBool .__ExclusiveMonitorSet v := by
      have hAll : kernelMaintainedCfgAtoms.all
          (fun x => match x with | .sysBool .__ExclusiveMonitorSet _ => false | _ => true) =
            true := by decide
      have hx := List.all_eq_true.mp hAll a hmem
      intro v hb; subst hb; simp at hx
    cases a with
    | sysBool b v =>
      have hb : b ≠ .__ExclusiveMonitorSet := fun e => hne v (e ▸ rfl)
      have ha := hK.atoms (.sysBool b v) hmem
      simpa [Atom.holds, Mem.ExclusiveMonitor.monitorSetState, Register.__ExclusiveMonitorSet,
        Regs.ref_Bool, RegMap.set, hb] using ha
    | _ => exact hK.atoms _ hmem
  have h4' : Register.ShouldAdvanceIT.get (Mem.ExclusiveMonitor.monitorSetState u).regs = false :=
    hI.1.1.2.2.2.1
  have h5' : ∀ va, Translate.cfgAt (Mem.ExclusiveMonitor.monitorSetState u) va =
      Translate.cfgAt sX va := fun va =>
    (hMH.monitorSet_cfgAt u va).trans (hI.1.1.2.2.2.2.1 va)
  have h6' : Cycle.TakenInv sX (Mem.ExclusiveMonitor.monitorSetState u) :=
    takenInv_congr' rfl rfl hI.1.1.2.2.2.2.2
  have hAg' : Agree Iesb.entryReadLocs sX.regs (Mem.ExclusiveMonitor.monitorSetState u).regs := by
    intro k hk
    have hne : k ≠ .bBool .__ExclusiveMonitorSet := by
      intro e; subst e; exact absurd hk (by decide)
    change k.copy sX.regs (Register.__ExclusiveMonitorSet.set true u.regs) =
      Register.__ExclusiveMonitorSet.set true u.regs
    rw [copy_comm_mon k hne sX.regs u.regs, hI.1.2 k hk]
  have hRes' : W.restore sX.regs (Mem.ExclusiveMonitor.monitorSetState u).regs = sX.regs := by
    have hp : W.Perm
        (Loc.bBool .__ExclusiveMonitorSet :: W.erase (.bBool .__ExclusiveMonitorSet)) :=
      List.perm_cons_erase hMon
    have h0 := hI.2
    rw [hRC.restore_perm hp hWd] at h0 ⊢
    change Footprint.restore (W.erase (.bBool .__ExclusiveMonitorSet)) sX.regs
        ((Loc.bBool .__ExclusiveMonitorSet).copy sX.regs
          (Register.__ExclusiveMonitorSet.set true u.regs)) = sX.regs
    rw [copy_absorb_mon]
    exact h0
  exact ⟨⟨⟨h1', h2', h3', h4', h5', h6'⟩, hAg'⟩, hRes'⟩

private theorem monitorAccess_facts' {W : Footprint} {sX s : State} (hI : ExecInvW W sX s)
    (op : MemOp) :
    (Mem.ExclusiveMonitor.monitorAccess op s).el = EL0 ∧
    (Mem.ExclusiveMonitor.monitorAccess op s).ss = SecurityState.SS_NonSecure ∧
    ((Mem.ExclusiveMonitor.monitorAccess op s).acctype = .AccessType_GPR ∨
      (Mem.ExclusiveMonitor.monitorAccess op s).acctype = .AccessType_ASIMD) ∧
    ((Mem.ExclusiveMonitor.monitorAccess op s).transactional = false ∧
      (Mem.ExclusiveMonitor.monitorAccess op s).nonfault = false ∧
      (Mem.ExclusiveMonitor.monitorAccess op s).firstfault = false ∧
      (Mem.ExclusiveMonitor.monitorAccess op s).ls64 = false ∧
      (Mem.ExclusiveMonitor.monitorAccess op s).tagaccess = false ∧
      (Mem.ExclusiveMonitor.monitorAccess op s).a32lsmd = false) ∧
    SecurityEncodingValid s.regs := by
  have hR := hI.1.1.1
  have hTme : featureAt s.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hNonSec := hR.2
  refine ⟨hR.1.user.el0, ?_, .inl rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, hR.1.user.securityEncoding⟩
  · show security0 s.regs = _
    unfold security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rfl
  · show tmeFlag s.regs = false
    simp [tmeFlag, hTme]

private theorem size_nat' {sz : Int} (h : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16) :
    ∃ n : Nat, sz = (n : Int) ∧ n ≤ 16 := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, rfl, by decide⟩
  · exact ⟨2, rfl, by decide⟩
  · exact ⟨4, rfl, by decide⟩
  · exact ⟨8, rfl, by decide⟩
  · exact ⟨16, rfl, by decide⟩

/-- D903: closes `S3V2Top.Leaves.memExclusiveArgs_gap` (v10 `S3GapExclusive`). -/
theorem memExclusiveArgs_gap
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts] :
    S3V2F.memExclusiveArgs_gap := by
  intro W sX u va size hWd hB hM hI
  constructor
  · intro hMon hq
    have hI1 := execInvW_setExclusiveMonitor' hWd hMon hI
    obtain ⟨n, hsz, hle⟩ := size_nat' (sz := size) hq
    obtain ⟨hEl, hSs, hK, hP, hSecV⟩ := monitorAccess_facts' hI1 .MemOp_LOAD
    obtain ⟨c, hSc⟩ := inScope_of_execInvW' hB hI1 va _ hEl hSs hK hP
    exact ⟨hMon, n, c, hsz, hle, hSc, memPremises_of_execInvW' hB hI1 hM, hSecV⟩
  · intro hq
    obtain ⟨n, hsz, hle⟩ := size_nat' (sz := size) hq
    obtain ⟨hEl, hSs, hK, hP, hSecV⟩ := monitorAccess_facts' hI .MemOp_STORE
    obtain ⟨c, hSc⟩ := inScope_of_execInvW' hB hI va _ hEl hSs hK hP
    exact ⟨n, c, hsz, hle, hSc, memPremises_of_execInvW' hB hI hM, hSecV⟩

end IsaWitness.Std.Cycle.Proof.S3V2Surge
