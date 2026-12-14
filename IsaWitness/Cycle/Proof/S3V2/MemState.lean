/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.Arch.Interface.Facts

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- `NoVaRangeStraddle`: bytes `va .. va+n-1` share VA bit 55 (TTBR0/TTBR1 range select). -/
def NoVaRangeStraddle' (va : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, (va + BitVec.ofNat 64 i).getLsbD 55 = va.getLsbD 55

theorem accFixed_of_execInvW' {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    {acc : AccessDescriptor}
    (hEl : acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0)
    (hSs : acc.ss = security0 u.regs ∨ acc.ss = .SS_NonSecure)
    (hTx : acc.transactional = tmeFlag u.regs ∨ acc.transactional = false) :
    acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧ acc.transactional = false := by
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hEl0 : acc.el = EL0 := hEl.elim (·.trans hStep.user.el0) id
  have hNs : acc.ss = .SS_NonSecure := hSs.elim (fun h => by
    rw [h]; unfold security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]; rfl) id
  have hTx0 : acc.transactional = false := hTx.elim (fun h => by
    rw [h]; simp [Mem.tmeFlag, hI.1.1.2.1.1.2.1]) id
  exact ⟨hEl0, hNs, hTx0⟩

theorem inQuantity16_toNat'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {va : BitVec 64} {n : Nat} (h : inQuantity16 va n) (hn : 1 ≤ n) (hn16 : n ≤ 16) :
    va.toNat % 16 + n ≤ 16 := by
  unfold inQuantity16 at h
  have h' := congrArg BitVec.toNat (beq_iff_eq.mp h)
  change (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) (16 : Nat)).toNat =
    (Align_bits va (16 : Nat)).toNat at h'
  rw [hDC.alignBits_toNat_n _ 16 (by decide), hDC.alignBits_toNat_n _ 16 (by decide)] at h'
  have hA : (BitVec.subInt (BitVec.addInt va (n : Int)) 1).toNat =
      (va.toNat + n + (2 ^ 64 - 1)) % 2 ^ 64 := by
    unfold Sail.BitVec.subInt Sail.BitVec.addInt
    simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
  rw [hA] at h'
  have := va.isLt
  omega

private theorem granuleBits_ge_ms (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

theorem page_of_quantity'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {c : Translate.Cfg} {m : Translate.PhysMem} {acc : Translate.Access}
    {va : BitVec 64} {n : Nat} (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    {alt : Translate.Alt} (member : alt ∈ (Translate.translate c m acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool}
    (outcome : alt.outcome = .ok pa attrs nG gp) :
    ∀ i < n, (pa + i) / 4096 = pa / 4096 := by
  intro i hi
  have kept := hAS.offsetKept c m acc va alt pa attrs nG gp member outcome
  have inQ := inQuantity16_toNat' quantity (by omega) (by omega)
  have dvd : 4096 ∣ 2 ^ Translate.granuleBits c.tgx := by
    have h := Nat.pow_dvd_pow 2 (granuleBits_ge_ms c.tgx)
    simpa using h
  have off : pa % 4096 = va.toNat % 4096 := by
    rw [← Nat.mod_mod_of_dvd pa dvd, kept, Nat.mod_mod_of_dvd _ dvd]
  have low : va.toNat % 4096 % 16 = va.toNat % 16 := Nat.mod_mod_of_dvd _ (by decide)
  omega

theorem bigEndian_false_of_execInvW'
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (acctype : AccessType) (hNotNV2 : (acctype == AccessType.AccessType_NV2) = false) :
    Translate.runVal (BigEndian acctype) u = some false := by
  have hStep := hI.1.1.1.1
  have hELX : sX.regs.PSTATE.EL = 0#2 := by
    have h := congrArg (fun r : Regs => r.PSTATE.EL) (hI.1.2 (.pstate .EL) (by decide))
    have h' : sX.regs.PSTATE.EL = u.regs.PSTATE.EL := by
      simpa only [Loc.copy, PField.get, PField.set] using h
    exact h'.trans hStep.user.el0
  have hNRWX : sX.regs.PSTATE.nRW = 0#1 := by
    have h := congrArg (fun r : Regs => r.PSTATE.nRW) (hI.1.2 (.pstate .nRW) (by decide))
    have h' : sX.regs.PSTATE.nRW = u.regs.PSTATE.nRW := by
      simpa only [Loc.copy, PField.get, PField.set] using h
    exact h'.trans hStep.user.aarch64
  have hEq := hSS.bigEndian_eq_of_regs acctype hNotNV2 (s := sX) (t := u)
    hStep.user.el0 hStep.user.aarch64 hStep.user.noAArch32Above hStep.user.aa64el0
    hELX hNRWX
    (execInvW_featureImpl_eq' hI).symm
    (execInvW_entry_b64' hI .HCR_EL2 (by decide)).symm
    (execInvW_entry_b64' hI .SCR_EL3 (by decide)).symm
    (execInvW_entry_b64' hI .SCTLR_EL1 (by decide)).symm
    (execInvW_entry_b64' hI .SCTLR_EL2 (by decide)).symm
  exact hEq.trans (hB.littleEndian acctype)

theorem readAlignment_eq'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    (va : BitVec 64) {n : Nat} (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    IsAligned__1 va (n : Int) = isAligned va n := by
  cases h : isAligned va n
  · exact hSU.isAligned1_false va n size h
  · exact hSPr.isAligned1_of va n (by omega) (by unfold isAligned at h; simpa using h)

theorem readHalf_of' {n : Nat} (h : n = 8 ∨ n = 16) : readHalf n = n / 2 := by
  rcases h with rfl | rfl <;> rfl

theorem half_inQuantity'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {va : BitVec 64} (h8 : va.toNat % 8 = 0) : inQuantity16 va 8 :=
  hSP.inQuantity16_of (by omega) (by omega)

theorem width_bounds' {n : Nat} (hW : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    1 ≤ n ∧ n ≤ 16 := by
  rcases hW with rfl | rfl | rfl | rfl | rfl <;> omega

theorem noStraddle_of_inQuantity'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {va : BitVec 64} {n : Nat} (h : inQuantity16 va n) (hn : 1 ≤ n) (hn16 : n ≤ 16) :
    NoVaRangeStraddle' va n := by
  have hq := inQuantity16_toNat' h hn hn16
  intro i hi
  have hv := va.isLt
  have key : (va.toNat + i % 2 ^ 64) % 2 ^ 64 / 2 ^ 55 = va.toNat / 2 ^ 55 := by
    simp only [Nat.reducePow] at *; omega
  simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.testBit_eq_decide_div_mod_eq, key]

theorem width_of_cross'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {va : BitVec 64} {n : Nat} (hW : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hCross : ¬ inQuantity16 va n) : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
  rcases hW with rfl | h | h | h | h
  · exact absurd (hSP.inQuantity16_of (by omega) (by omega)) hCross
  all_goals simp [h]

theorem misaligned_of_cross'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    {va : BitVec 64} {n : Nat} (hW : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hCross : ¬ inQuantity16 va n) : IsAligned__1 va (n : Int) = false := by
  apply hSU.isAligned1_false va n hW
  cases h : isAligned va n
  · rfl
  · exact absurd (hSP.inQuantity16_of_aligned hW h) hCross

theorem takenInv_pageBacked'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {sX u : State} (hB : DataMemoryBacked sX) (hTI : TakenInv sX u)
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
    rw [← haddr]; exact hbr.2
  · have hbr := hPage (pa % 4096 + i) (by omega)
    have haddr : pageBase pa + (pa % 4096 + i) = pa + i := by omega
    have huSome : (u.mem.get? (pa + i)).isSome := takenInv_dom' hTI _ (haddr ▸ hbr.1)
    exact hSP.applyUpdate_isSome c.ee u.mem alt.update (pa + i) huSome

private theorem walkFrom_reads_aligned'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    (c : Translate.Cfg) (m : Translate.PhysMem) (va : BitVec 64) :
    ∀ fuel level base perms, base % 8 = 0 →
      ∀ d ∈ (c.walkFrom m va fuel level base perms).1, d % 8 = 0 := by
  intro fuel
  induction fuel with
  | zero => intro level base perms _ d hd; simp [Translate.Cfg.walkFrom] at hd
  | succ f ih =>
    intro level base perms hbase d hd
    unfold Translate.Cfg.walkFrom at hd
    dsimp only at hd
    split at hd
    · simp at hd
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hAS.descAddr_aligned c level base va hbase
      · split at hd
        · simp at hd
        · split at hd
          · exact ih _ _ _ (hAS.nextTable_aligned c _) d hd
          · split at hd
            · repeat' (split at hd <;> try simp at hd)
              all_goals simp at hd
            · simp at hd

private theorem translate_reads_aligned'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Translate.Cfg) (m : Translate.PhysMem) (acc : Translate.Access) (va : BitVec 64) :
    ∀ d ∈ (Translate.translate c m acc va).reads, d % 8 = 0 := by
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · unfold Translate.translate; simp [hc]
  · rw [hPW.translate_reads c m acc va hc]
    exact walkFrom_reads_aligned' c m va 4 _ _ _ (hAS.tableBase0_aligned c)

private theorem memOf_eq_of_get?_eq' {s1 s2 : State} {a : Nat}
    (h : s1.mem.get? a = s2.mem.get? a) :
    Translate.memOf s1 a = Translate.memOf s2 a := by
  unfold Translate.memOf
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h]

private theorem flagsOnly_trans' {d1 d2 d3 : BitVec 64}
    (h12 : Translate.FlagsOnly d1 d2) (h23 : Translate.FlagsOnly d2 d3) :
    Translate.FlagsOnly d1 d3 :=
  fun k h7 h10 => (h23 k h7 h10).trans (h12 k h7 h10)

private theorem descStep_leafUpdate'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    {c : Translate.Cfg} {d0 d1 : BitVec 64} {a : Nat} {af db : Bool} {u : Translate.LeafUpdate}
    (h : DescStep c d0 d1)
    (hlu : Translate.leafUpdate a d1 af db = some u)
    (haf : af = true → c.ha = true) (hdb : db = true → c.dbmWritable d1.toNat = true) :
    DescStep c d0 u.new := by
  obtain ⟨hfo, hbits⟩ := hAS.leafUpdate_bits a d1 af db u hlu
  obtain ⟨hf, h10, hha, h7⟩ := h
  have hdbm : c.dbmWritable d1.toNat = c.dbmWritable d0.toNat := by
    unfold Translate.Cfg.dbmWritable; rw [hf 51 (by omega) (by omega)]
  refine ⟨flagsOnly_trans' hf hfo, fun h0 => ?_, fun hh => ?_, ?_⟩
  · have h1 := h10 h0
    change u.new.getLsbD 10 = true
    rw [hbits]; simp [show d1.getLsbD 10 = true from h1]
  · have haf0 : af = false := by
      cases af with
      | false => rfl
      | true => exact absurd (haf rfl) (by simp [hh])
    have e := hha hh
    change u.new.getLsbD 10 = d0.getLsbD 10
    rw [hbits, haf0]
    simp only [show (decide (10 = 7)) = false by decide, Bool.false_and, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.false_or]
    exact e
  · rcases h7 with hdw | e
    · exact Or.inl hdw
    · by_cases hdw : c.dbmWritable d0.toNat = true
      · exact Or.inl hdw
      · right
        have hdb0 : db = false := by
          cases db with
          | false => rfl
          | true => exact absurd (hdbm ▸ hdb rfl) hdw
        change u.new.getLsbD 7 = d0.getLsbD 7
        rw [hbits, hdb0]
        simp only [show (decide (7 = 10)) = false by decide, Bool.false_and, Bool.false_or,
          Bool.and_false, Bool.not_false, Bool.and_true]
        exact e

theorem takenInv_update_at'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {s e e' : State} (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfg : Translate.cfgAt s va = some c)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts)
    {u : Translate.LeafUpdate} (hu : alt.update = some u)
    (htags : e'.tags = e.tags) (hmem : e'.mem = Translate.applyUpdate c.ee e.mem (some u)) :
    TakenInv s e' := by
  have hreads := (takenInv_translate' hI hcfg acc).1
  obtain ⟨htag, hloc, hflag, hdom⟩ := hI
  obtain ⟨hA8, hAr, hold, af, db, haf, hdb, hlu⟩ :=
    hAS.walkUpdateIsFlags c (Translate.memOf e) acc va alt u halt hu
  have hAs : u.addr ∈ (Translate.translate c (Translate.memOf s) acc va).reads := hreads ▸ hAr
  have hm' : Translate.memOf e' = Translate.writeDesc (Translate.memOf e) c.ee u.addr u.new := by
    unfold Translate.memOf; rw [hmem]
    exact hSP.memOf_applyUpdate c.ee e.mem u
  refine ⟨htags.trans htag, fun a ha => ?_, fun va' c' acc' hc' d hd => ?_,
    fun a ha => by rw [hmem]; exact hSP.applyUpdate_isSome c.ee e.mem (some u) a (hdom a ha)⟩
  · by_cases he : e'.mem.get? a = e.mem.get? a
    · exact hloc a (he ▸ ha)
    · refine .inr ⟨va, c, acc, hcfg, u.addr, hAs, ?_⟩
      apply Classical.byContradiction
      intro hout; apply he
      rw [hmem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
      exact hAS.applyUpdate_get?_outside c.ee e.mem (some u) a fun u' hu' i hi hia => by
        cases hu'; omega
  · obtain ⟨-, hee, hha, hhd⟩ := hAS.cfgAtSharedWalkControls s va va' c c' hcfg hc'
    have hd8 := translate_reads_aligned' c' (Translate.memOf s) acc' va' d hd
    rw [hm', hee]
    by_cases hda : d = u.addr
    · subst hda
      rw [hAS.readDesc_writeDesc]
      have h0 := hflag va' c' acc' hc' u.addr hd
      rw [show Translate.readDesc (Translate.memOf e) c'.ee u.addr = u.old by rw [hold, hee]] at h0
      refine descStep_leafUpdate' h0 hlu (fun h => hha ▸ haf h) (fun h => ?_)
      have := (hdb h).2
      unfold Translate.Cfg.dbmWritable at this ⊢
      rw [← hha, ← hhd]; exact this
    · rw [hAS.readDesc_writeDesc_other _ _ _ _ _ hA8 hd8 hda]
      exact hflag va' c' acc' hc' d hd

theorem takenInv_readPost'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {sX u t : State} (hTI : TakenInv sX u)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfgX : Translate.cfgAt sX va = some c) {n : Nat} {v : BitVec (n * 8)}
    (hpost : ReadPost u (Translate.translate c (Translate.memOf u) acc va) c.ee n v t) :
    TakenInv sX t := by
  obtain ⟨alt, halt, _, _, _, _, _, _, hmem, _, _, _, _, htags⟩ := hpost
  cases hu : alt.update with
  | none =>
    exact takenInv_congr' (e := u) (by rw [hmem, hu]; rfl) htags hTI
  | some upd =>
    exact takenInv_update_at' hTI hcfgX halt hu htags (by rw [hmem, hu])

theorem takenInv_walkUpdated'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hcfgsX : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    {m' : Std.ExtHashMap Nat (BitVec 8)}
    (hwalk : Translate.Proof.WalkUpdated c acc va n u.mem m') :
    TakenInv sX { u with mem := m' } := by
  exact hwalk (fun m => TakenInv sX { u with mem := m }) hI.1.1.2.2.2.2.2 fun x y hprev hstep => by
    obtain ⟨aligned, j, hj, alt, halt, rfl⟩ := hstep
    cases hu : alt.update with
    | none =>
      exact takenInv_congr' (e := { u with mem := x })
        (by simp [Translate.applyUpdate, hu]) rfl hprev
    | some upd => exact takenInv_update_at' hprev (hcfgsX j hj) halt hu rfl (by simp [hu])

private theorem s1Enabled_asimd_eq_gpr_ms {r : Regime} (hv1 : Translate.isV1Regime r = true)
    (t : State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_ASIMD) t =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) t := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

theorem inScope_of_sameRegs_takenInv'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {W : Footprint} {sX u t : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (hr : t.regs = u.regs) (hTI : TakenInv sX t)
    (va : BitVec 64) (acc : AccessDescriptor)
    (hEl0 : acc.el = EL0) (hNs : acc.ss = .SS_NonSecure)
    (hKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hPlain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) :
    ∃ c : Translate.Cfg, Translate.InScope t va acc c := by
  have hCfgEqU : Translate.cfgAt u va = Translate.cfgAt sX va := hI.1.1.2.2.2.2.1 va
  obtain ⟨c, hcX⟩ := Option.isSome_iff_exists.mp (hB.cfg va)
  have hcU : Translate.cfgAt u va = some c := hCfgEqU.trans hcX
  have hcT : Translate.cfgAt t va = some c := hFT.cfgAt_some_of_regs hcU hr
  have hCfgEqT : Translate.cfgAt t va = Translate.cfgAt sX va := hcT.trans hcX.symm
  obtain ⟨_, hFacts⟩ := hTF.cfgAt_facts hcT
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hSec0U : security0 u.regs = .SS_NonSecure := by
    unfold security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]; rfl
  have hCurSS : Translate.runVal (CurrentSecurityState ()) t = some acc.ss := by
    rw [hNs]
    have hcur := hSec.securityStateAtEL0_run t (hr.symm ▸ hStep.user.noAArch32Above)
      (hr.symm ▸ hStep.user.securityEncoding)
    have hEl0T : t.regs.PSTATE.EL = EL0 := hr.symm ▸ hStep.user.el0
    unfold Translate.runVal CurrentSecurityState
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, hEl0T]
    rw [hcur]; simp only [hr, hSec0U]
  have hS1 : Translate.runVal (AArch64_S1Enabled c.regime acc.acctype) t = some true := by
    rcases hKind with hGpr | hAsimd
    · rw [hGpr]; exact hFacts.s1
    · rw [hAsimd, s1Enabled_asimd_eq_gpr_ms hFacts.v1 t]; exact hFacts.s1
  have hFetchFalse : (Translate.accessOf acc true).fetch = false := by
    unfold Translate.accessOf
    rcases hKind with h | h <;> rw [h] <;> rfl
  refine ⟨c, {
    cfg := hcT, el0 := hEl0, nonsecure := hNs
    kind := by rcases hKind with h | h; exact .inl h; exact .inr (.inr h)
    plain := hPlain, s1on := hS1
    execEL0 := hr.symm ▸ hStep.user.el0
    aarch64 := hr.symm ▸ hStep.user.aarch64
    aa64el0 := hr.symm ▸ hStep.user.aa64el0
    noA32 := hr.symm ▸ hStep.user.noAArch32Above
    curSS := hCurSS
    noSPE := hr.symm ▸ hStep.off.speIdle
    debugQuiet := hSS.el0_scope_debug_of_regs hr hStep.user hStep.off hNonSec.1 hSec0U
    descMem := by
      intro a ha i hi
      have hbr := takenInv_walkBacked' hB hTI hcT hCfgEqT hFetchFalse a ha i hi
      have hm := hbr.2
      unfold Translate.isMMIO at hm
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
      exact ⟨hbr.1, hm.1, hm.2⟩
  }⟩

theorem quantityBacked_of_sameRegs_takenInv'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {W : Footprint} {sX u t : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (hr : t.regs = u.regs) (hTI : TakenInv sX t)
    {va : BitVec 64} {c : Translate.Cfg} (hcfg : Translate.cfgAt t va = some c)
    {a : Translate.Access} (hf : a.fetch = false) {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hQ : inQuantity16 va n) :
    ∀ alt ∈ (Translate.translate c (Translate.memOf t) a va).alts,
      ∀ pa at' g p, alt.outcome = .ok pa at' g p →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome := by
  intro alt halt pa at' g p hok
  have hpage := page_of_quantity' width hQ halt hok
  have hoff : pa % 4096 + n ≤ 4096 := by have h := hpage (n - 1) (by omega); omega
  have hcU : Translate.cfgAt u va = some c := hFT.cfgAt_some_of_regs hcfg hr.symm
  have hcfgEq : Translate.cfgAt t va = Translate.cfgAt sX va :=
    hcfg.trans (hcU.symm.trans (hI.1.1.2.2.2.2.1 va))
  exact takenInv_pageBacked' hB hTI hcfg hcfgEq hf halt hok hoff

theorem quantityBacked_of_execInvW'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {c : Translate.Cfg} (hcfg : Translate.cfgAt u va = some c)
    {a : Translate.Access} (hf : a.fetch = false) {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hQ : inQuantity16 va n) :
    ∀ alt ∈ (Translate.translate c (Translate.memOf u) a va).alts,
      ∀ pa at' g p, alt.outcome = .ok pa at' g p →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome :=
  quantityBacked_of_sameRegs_takenInv' hB hI rfl hI.1.1.2.2.2.2.2 hcfg hf width hQ

theorem straddle_cfgs'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg} (hcfg : Translate.cfgAt u va = some c)
    (hNS : NoVaRangeStraddle' va n) :
    (∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) ∧
      (∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c) := by
  have hu : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c := fun j hj =>
    (hAS.cfgAt_sameVARange u va (va + BitVec.ofNat 64 j) (hNS j hj)).trans hcfg
  exact ⟨hu, fun j hj => (hI.1.1.2.2.2.2.1 (va + BitVec.ofNat 64 j)).symm.trans (hu j hj)⟩

private theorem straddle_hasHigh' {va : BitVec 64} {n : Nat} (hS : ¬ NoVaRangeStraddle' va n)
    (h55 : va.getLsbD 55 = false) :
    ∃ i < n, (va + BitVec.ofNat 64 i).getLsbD 55 = true := by
  apply Classical.byContradiction
  intro hno; apply hS; intro i hi
  cases h : (va + BitVec.ofNat 64 i).getLsbD 55
  · exact h55.symm
  · exact (hno ⟨i, hi, h⟩).elim

private theorem bit54_of_cross' {va : BitVec 64} {i : Nat} (hi : i < 16)
    (h55 : va.getLsbD 55 = false) (h55' : (va + BitVec.ofNat 64 i).getLsbD 55 = true) :
    va.getLsbD 54 = true := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at *
  have hv := va.isLt; simp only [Nat.reducePow] at hv; omega

private theorem vaOutOfRange_of_bit54' {c : Translate.Cfg} (a : Translate.Access) {va : BitVec 64}
    (hia : c.iaBits ≤ 54) (h55 : va.getLsbD 55 = false) (h54 : va.getLsbD 54 = true) :
    c.vaOutOfRange a va = true := by
  have htop : 55 ≤ c.addrTop a := by unfold Cfg.addrTop; split <;> (try split) <;> omega
  unfold Cfg.vaOutOfRange; dsimp only
  rw [ite_eq_right (show ¬ c.addrTop a < c.iaBits by omega)]
  simp only [upperHalf, h55, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq]
  intro hz
  have := congrArg (fun x => x.testBit (54 - c.iaBits)) hz
  simp only [field, Nat.testBit_mod_two_pow, Nat.zero_testBit] at this
  have hlt : 54 - c.iaBits < c.addrTop a + 1 - c.iaBits := by omega
  simp only [BitVec.getLsbD] at h54
  have key : (va.toNat >>> c.iaBits).testBit (54 - c.iaBits) = true := by
    rw [Nat.testBit_shiftRight, show c.iaBits + (54 - c.iaBits) = 54 by omega]; exact h54
  simp [hlt, key] at this

theorem straddle_faults'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    {s : State} {va : BitVec 64} {n : Nat} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt s va = some c) (hn : n ≤ 16)
    (hS : ¬ NoVaRangeStraddle' va n) (noRme : featureAt s.regs .FEAT_RME = false)
    (hk : EL0E0pd1 s.regs) :
    ∀ (m : Translate.PhysMem) (acc : Translate.Access),
      ∀ alt ∈ (Translate.translate c m acc va).alts,
        ∃ kind level, alt.outcome = .fault kind level := by
  intro m acc
  have hblk : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true := by
    cases h55 : va.getLsbD 55
    · obtain ⟨i, hi, hhi⟩ := straddle_hasHigh' hS h55
      have h54 := bit54_of_cross' (by omega) h55 hhi
      have hia : c.iaBits ≤ 54 := by have := hAS.txsz_ge_12 hcfg; unfold Cfg.iaBits; omega
      simp [vaOutOfRange_of_bit54' acc hia h55 h54]
    · obtain ⟨_, hF⟩ := hTF.cfgAt_facts hcfg
      have hR := hSS.el0_regime_e0pd1 noRme hF.regime hk
      have he0 : c.e0pd = true :=
        hAS.e0pd_upper_tcr hcfg h55 hR.1 hR.2.1 hR.2.2
      simp [he0]
  unfold Translate.translate
  simp only [hblk, ite_true, List.mem_singleton]
  rintro alt rfl; exact ⟨_, _, rfl⟩

theorem faults_of'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) {va : BitVec 64}
    {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hSc : Translate.InScope u va acc c) (hn : n ≤ 16) (hS : ¬ NoVaRangeStraddle' va n) :
    ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level :=
  fun m _ => straddle_faults' hSc.cfg hn hS hI.1.1.1.2.1 hI.1.1.2.2.1.e0pd1 m _

theorem readPost_false' {c : Translate.Cfg} {va : BitVec 64} {acc : AccessDescriptor}
    (hF : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    {m : Translate.PhysMem} {aligned : Bool} {s : State} {ee : Bool} {n : Nat}
    {v : BitVec (n * 8)} {t : State}
    (h : ReadPost s (Translate.translate c m (Translate.accessOf acc aligned) va) ee n v t) :
    False := by
  obtain ⟨alt, member, pa, a, g, p, ok, -⟩ := h
  obtain ⟨kind, level, fault⟩ := hF m aligned alt member
  rw [fault] at ok; cases ok

theorem storePost_false' {c : Translate.Cfg} {va : BitVec 64} {acc : AccessDescriptor}
    (hF : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    {m : Translate.PhysMem} {aligned : Bool} {s : State} {ee : Bool} {n : Nat}
    {v : BitVec (8 * n)} {t : State}
    (h : StorePost s (Translate.translate c m (Translate.accessOf acc aligned) va) ee n v t) :
    False := by
  obtain ⟨alt, member, pa, a, g, p, ok, -⟩ := h
  obtain ⟨kind, level, fault⟩ := hF m aligned alt member
  rw [fault] at ok; cases ok

theorem pairPost_false' {c : Translate.Cfg} {va : BitVec 64} {acc : AccessDescriptor}
    (hF : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    {m : Translate.PhysMem} {aligned : Bool} {s : State} {ee : Bool} {n : Nat}
    {v : BitVec (8 * n)} {t : State}
    (h : PairPost s (Translate.translate c m (Translate.accessOf acc aligned) va) ee n v t) :
    False := by
  obtain ⟨alt, member, pa, a, g, p, ok, -⟩ := h
  obtain ⟨kind, level, fault⟩ := hF m aligned alt member
  rw [fault] at ok; cases ok

end IsaWitness.Std.Cycle.Proof.S3V2Surge
