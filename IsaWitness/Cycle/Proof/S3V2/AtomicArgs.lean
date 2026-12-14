/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Proof.S3V2.RunOK
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.Arch.Interface.Facts

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Translate IsaWitness.Std.Cycle.Proof.S3V2Surge

namespace IsaWitness.Std.Cycle.Proof.S3V2Atomic
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem alignBits16_toNat' (x : BitVec 64) :
    (Align_bits x 16).toNat = x.toNat / 16 * 16 := by
  unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
  have hlt := x.isLt
  have hnat : (BitVec.toNatInt x) = (x.toNat : Int) := rfl
  simp [hnat]
  split
  · rename_i hc
    exfalso
    have : ¬ ((x.toNat : Int) < 0) := by omega
    simp_all
  · have hm : ((x.toNat : Int) / 16 * 16 % 2 ^ (BitVec.length x + 1)) =
        (x.toNat : Int) / 16 * 16 :=
      Int.emod_eq_of_lt (by omega)
        (by show (x.toNat : Int) / 16 * 16 < 2 ^ (64 + 1); omega)
    rw [hm]
    omega

private theorem inQuantity16_toNat' {va : BitVec 64} {n : Nat}
    (h : inQuantity16 va n) (hn : 1 ≤ n) (hn16 : n ≤ 16) :
    va.toNat % 16 + n ≤ 16 := by
  unfold inQuantity16 at h
  have h' := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [alignBits16_toNat', alignBits16_toNat'] at h'
  have hA : (BitVec.subInt (BitVec.addInt va (n : Int)) 1).toNat =
      (va.toNat + n + (2 ^ 64 - 1)) % 2 ^ 64 := by
    change (va + BitVec.ofInt 64 (n : Int) - BitVec.ofInt 64 1).toNat = _
    simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofInt]
    omega
  rw [hA] at h'
  have := va.isLt
  omega

private theorem granuleBits_ge' (g : TGx) : 12 ≤ Translate.granuleBits g := by
  cases g <;> decide

private theorem page_of_quantity'
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {c : Translate.Cfg} {m : Translate.PhysMem} {acc : Translate.Access}
    {va : BitVec 64} {n : Nat} (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    {alt : Translate.Alt} (member : alt ∈ (Translate.translate c m acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool}
    (outcome : alt.outcome = .ok pa attrs nG gp) :
    ∀ i < n, (pa + i) / 4096 = pa / 4096 := by
  intro i hi
  have kept := hDC.offsetKept c m acc va alt pa attrs nG gp member outcome
  have inQ := inQuantity16_toNat' quantity (by omega) (by omega)
  have dvd : 4096 ∣ 2 ^ Translate.granuleBits c.tgx := by
    have h := Nat.pow_dvd_pow 2 (granuleBits_ge' c.tgx)
    simpa using h
  have off : pa % 4096 = va.toNat % 4096 := by
    rw [← Nat.mod_mod_of_dvd pa dvd, kept, Nat.mod_mod_of_dvd _ dvd]
  have low : va.toNat % 4096 % 16 = va.toNat % 16 := Nat.mod_mod_of_dvd _ (by decide)
  omega

private theorem takenInv_pageBacked'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {sX u : State} (hB : DataMemoryBacked sX) (hTI : Cycle.TakenInv sX u)
    {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt u va = some c) (hcfgEq : Translate.cfgAt u va = Translate.cfgAt sX va)
    {a : Translate.Access} (hf : a.fetch = false)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf u) a va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool}
    (hok : alt.outcome = .ok pa attrs nG gp)
    {n : Nat} (hoff : pa % 4096 + n ≤ 4096) :
    (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
      ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome := by
  have hcfgX : Translate.cfgAt sX va = some c := hcfgEq.symm.trans hcfg
  have ⟨_, hAlts⟩ := takenInv_translate' hTI hcfgX a
  obtain ⟨alt0, halt0, hok0⟩ := hAlts alt halt pa attrs nG gp hok
  obtain ⟨hBound, hPage⟩ := hB.pageBacked va c hcfgX a hf alt0 halt0 pa attrs nG gp hok0
  have hpaEq : pa = pageBase pa + pa % 4096 := by unfold pageBase; omega
  refine ⟨fun i hi => ?_, by omega, fun i hi => ?_⟩
  · have hbr := hPage (pa % 4096 + i) (by omega)
    have haddr : pageBase pa + (pa % 4096 + i) = pa + i := by omega
    rw [← haddr]
    exact hbr.2
  · have hbr := hPage (pa % 4096 + i) (by omega)
    have haddr : pageBase pa + (pa % 4096 + i) = pa + i := by omega
    have huSome : (u.mem.get? (pa + i)).isSome := takenInv_dom' hTI _ (haddr ▸ hbr.1)
    exact hSP.applyUpdate_isSome c.ee u.mem alt.update (pa + i) huSome

private theorem atomicChunks_of_execInvW'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt u va = some c) {a : Translate.Access} (hf : a.fetch = false) {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) a va).alts,
      ∀ pa at' g p, alt.outcome = .ok pa at' g p →
        DataChunk (Translate.applyUpdate c.ee u.mem alt.update) pa n := by
  intro hQ alt halt pa at' g p hok
  have hpage := page_of_quantity' width hQ halt hok
  have hoff : pa % 4096 + n ≤ 4096 := by
    have h := hpage (n - 1) (by omega)
    omega
  have hcfgEq : Translate.cfgAt u va = Translate.cfgAt sX va := hI.1.1.2.2.2.2.1 va
  obtain ⟨hmm, _, hsome⟩ :=
    takenInv_pageBacked' hB hI.1.1.2.2.2.2.2 hcfg hcfgEq hf halt hok hoff
  exact ⟨hmm, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem execInvW_bigEnd0_eq' {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) : LdstKit.BigEnd.bigEnd0 u.regs = LdstKit.BigEnd.bigEnd0 sX.regs := by
  have hFI := execInvW_featureImpl_eq' hI
  have hHCR := execInvW_entry_b64' hI .HCR_EL2 (by decide)
  have hSCR := execInvW_entry_b64' hI .SCR_EL3 (by decide)
  have hS1 := execInvW_entry_b64' hI .SCTLR_EL1 (by decide)
  have hS2 := execInvW_entry_b64' hI .SCTLR_EL2 (by decide)
  unfold LdstKit.BigEnd.bigEnd0 LdstKit.sctlr0 SimdAccess.hostAt SimdAccess.el2At
    SimdAccess.hostBits
    SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure SimdAccess.secureEL2
    SimdAccess.secureEL2Allowed
  simp only [Register.HCR_EL2, Register.SCR_EL3, Register.SCTLR_EL1, Register.SCTLR_EL2,
    Regs.ref_BitVec_64, featureAt, hFI, hHCR, hSCR, hS1, hS2]
  rfl

private theorem bigEnd_false_of_execInvW'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [hPair : IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts]
    {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) : LdstKit.bigEnd u.regs = false := by
  have hu := hI.1.1.1.1.user
  have hPreU : LdstKit.BigEnd.bigEndPre u.regs :=
    ⟨hu.el0, hu.aarch64, hu.noAArch32Above, hu.aa64el0⟩
  have hPreX : LdstKit.BigEnd.bigEndPre sX.regs := by
    have hEL : sX.regs.PSTATE.EL = u.regs.PSTATE.EL := by
      have h := congrArg (fun r : Regs => r.PSTATE.EL)
        (hI.1.2 (.pstate .EL) (by decide))
      simpa only [Loc.copy, PField.get, PField.set] using h
    have hNRW : sX.regs.PSTATE.nRW = u.regs.PSTATE.nRW := by
      have h := congrArg (fun r : Regs => r.PSTATE.nRW)
        (hI.1.2 (.pstate .nRW) (by decide))
      simpa only [Loc.copy, PField.get, PField.set] using h
    have hFI := execInvW_featureImpl_eq' hI
    refine ⟨hEL.trans hPreU.1, hNRW.trans hPreU.2.1, ?_, ?_⟩
    · simp only [Regime.noAArch32Above, featureAt, ← hFI]; exact hPreU.2.2.1
    · simp only [featureAt, ← hFI]; exact hPreU.2.2.2
  have hRunU : Translate.runVal (BigEndian .AccessType_GPR) u =
      some (LdstKit.BigEnd.bigEnd0 u.regs) := by
    unfold Translate.runVal
    rw [hBE.bigEndian_run' .AccessType_GPR rfl u hPreU]
  have hRunX : Translate.runVal (BigEndian .AccessType_GPR) sX =
      some (LdstKit.BigEnd.bigEnd0 sX.regs) := by
    unfold Translate.runVal
    rw [hBE.bigEndian_run' .AccessType_GPR rfl sX hPreX]
  have h : Translate.runVal (BigEndian .AccessType_GPR) u = some false := by
    rw [hRunU, execInvW_bigEnd0_eq' hI, ← hRunX]
    exact hB.littleEndian .AccessType_GPR
  have hr := hPair.bigEndian_run u hu.el0 hu.aarch64 hu.noAArch32Above hu.aa64el0
  unfold Translate.runVal at h
  rw [hr] at h
  simpa using h

/-- D971: proves `S3V2Top.Facts.memAtomicArgs_of_gapCtx` (v10 `S3GapAtomicArgs` + `S3GapAtomic`)
parameterized by `memPremises_reachExec` and `reachExec_execInv`. -/
theorem memAtomicArgs_of_gapCtx
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hSH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [hPair : IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {canon : InventoryWitnesses}
    (hMR : S3V2F.memPremises_reachExec canon)
    (hRE : S3V2F.reachExec_execInv canon) :
    S3V2F.memAtomicArgs_of_gapCtx canon := by
  intro W sX u k va cmp op acc inv s c acc0 sF drawn w H hReach hSO0 hB hI hQ
  have hQ' := hQ
  unfold PartTakenQ at hQ'
  obtain ⟨hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, hAt, hRcw, hSize, hR, hW, hE⟩ := hQ'
  obtain ⟨n, rfl, hn⟩ := hSize
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hEl0 : acc.el = EL0 := hEl.trans hStep.user.el0
  have hNs : acc.ss = SecurityState.SS_NonSecure := by
    rw [hSs]; unfold Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rfl
  have hTx0 : acc.transactional = false := by
    rw [hTx]; simp [Mem.tmeFlag, hI.1.1.2.1.1.2.1]
  obtain ⟨c', hSc⟩ := inScope_of_execInvW' hB hI va acc hEl0 hNs (Or.inl hTy)
    ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
  have hf : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
    simp only [Translate.accessOf, hTy]; decide
  have hM := hMR H hReach H.memCfg
  have hFI := (hRE H hReach).2.2.2
  have hSO : featureAt sX.regs .FEAT_MTE_STORE_ONLY = false := by
    rw [← hSO0]; simp [featureAt, hFI]
  exact ⟨n, rfl, c', hSc, ⟨hTy, hR, hW, hAt, hE, hRcw⟩, memPremises_of_execInvW' hB hI hM,
    (by simp only [featureAt, execInvW_featureImpl_eq' hI]; exact hSO),
    bigEnd_false_of_execInvW' hB hI, hn,
    atomicChunks_of_execInvW' hB hI hSc.cfg hf hn, fun _ _ _ => rfl⟩

end IsaWitness.Std.Cycle.Proof.S3V2Atomic
