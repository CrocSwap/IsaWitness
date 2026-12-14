/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.CallDispatch
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Proof.S3V2.WriteV2Base
public import IsaWitness.Cycle.Proof.S3V2.StraddleWriteP
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Interface.S3CallSub
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Step.Interface.S3WriteP
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Std.Cycle.Proof.S3V2CallDispatch
open IsaWitness.ModelIface.Step.S3CallSub
open IsaWitness.ModelIface.Step.S3DcVa (EdscrPreserved12)

namespace IsaWitness.Std.Cycle.Proof.S3V2CallSub
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem runOK2_of_taken {W : Footprint} {sX : State} {α : Type}
    {res : EStateM.Result (Sail.Error exception) State α} {tE : State}
    (hErr : res = .error (.User (.Error_ExceptionTaken ())) tE)
    (hDone : ExcTakenDone W sX tE) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) res := by
  rw [hErr]
  exact ⟨by unfold AllowedExc; decide,
    by rw [ite_eq_left (show IsExceptionTaken (.Error_ExceptionTaken ()) = true by rfl)]
       exact hDone⟩

private theorem takenInv_of_alt
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    {sX t : State} {va : BitVec 64} {acc : Translate.Access} {c : Translate.Cfg}
    {alt : Translate.Alt}
    (hTI : TakenInv sX t) (hcfgX : Translate.cfgAt sX va = some c)
    (halt : alt ∈ (Translate.translate c (Translate.memOf t) acc va).alts) :
    TakenInv sX { t with mem := Translate.applyUpdate c.ee t.mem alt.update } := by
  cases hu : alt.update with
  | none =>
    exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate, hu]) rfl hTI
  | some upd =>
    exact takenInv_update_at' hTI hcfgX halt hu rfl (by simp [hu])

private theorem storeBytes_isSome_cs {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (a : Nat) (h : (m.get? a).isSome) :
    ((storeBytes m pa v).get? a).isSome := by
  have hfold : ∀ (ps : List (Nat × BitVec 8)) (m0 : Std.ExtHashMap Nat (BitVec 8)),
      (m0.get? a).isSome →
        ((ps.foldl (fun acc p => acc.insert p.1 p.2) m0).get? a).isSome := by
    intro ps
    induction ps with
    | nil => intro m0 hm0; exact hm0
    | cons p ps ih =>
      intro m0 hm0
      refine ih _ ?_
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rwa [← Std.ExtHashMap.get?_eq_getElem?]
  exact hfold _ m h

private theorem storeBytes_getElem?_out_cs {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (a : Nat) (h : ∀ i < n, pa + i ≠ a) :
    (storeBytes m pa v)[a]? = m[a]? := by
  have hfold : ∀ (ps : List (Nat × BitVec 8)) (m0 : Std.ExtHashMap Nat (BitVec 8)),
      (∀ p ∈ ps, p.1 ≠ a) → (ps.foldl (fun acc p => acc.insert p.1 p.2) m0)[a]? = m0[a]? := by
    intro ps
    induction ps with
    | nil => intro m0 _; rfl
    | cons p ps ih =>
      intro m0 hp
      rw [List.foldl_cons, ih _ (fun q hq => hp q (.tail _ hq)), Std.ExtHashMap.getElem?_insert]
      have hne : (p.1 == a) = false := beq_false_of_ne (hp p (.head _))
      simp [hne]
  refine hfold _ m (fun p hp => ?_)
  rw [List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  exact h i.val i.isLt

private theorem applyUpdate_isSome_cs (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option Translate.LeafUpdate) (a : Nat) (h : (m.get? a).isSome) :
    ((Translate.applyUpdate ee m u).get? a).isSome := by
  cases u with
  | none => exact h
  | some upd =>
    unfold Translate.applyUpdate
    have hfold : ∀ (is : List Nat) (m0 : Std.ExtHashMap Nat (BitVec 8)),
        (m0.get? a).isSome →
          ((is.foldl (fun m i =>
            let sh := 8 * if ee = true then 7 - i else i
            m.insert (upd.addr + i) (BitVec.ofNat 8 (upd.new.toNat >>> sh))) m0).get? a).isSome :=
              by
      intro is
      induction is with
      | nil => intro m0 hm0; exact hm0
      | cons i is ih =>
        intro m0 hm0
        refine ih _ ?_
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · rwa [← Std.ExtHashMap.get?_eq_getElem?]
    exact hfold _ m h

private theorem inScope_of_regs_mem_cs
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hSc : Translate.InScope s va acc c) (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    Translate.InScope t va acc c :=
  hSP.inScope_transport hSc hr (by unfold Translate.memOf; rw [hm]) (fun x hx => by rwa [hm])

private theorem exists_bv_of_backed (m : Std.ExtHashMap Nat (BitVec 8)) (pa k : Nat)
    (h : ∀ i < k, (m.get? (pa + i)).isSome) :
    ∃ v : BitVec (k * 8), ∀ i < k, m.get? (pa + i) = some (v.extractLsb' (8 * i) 8) := by
  induction k generalizing pa with
  | zero => exact ⟨0#0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨w, hw⟩ := ih (pa + 1) (fun i hi => by
      have h' := h (i + 1) (by omega)
      rwa [show pa + 1 + i = pa + (i + 1) by omega])
    refine ⟨BitVec.cast (by omega) (w ++ b), fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [Nat.add_zero, hb]
      apply congrArg some
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        Nat.mul_zero, Nat.zero_add, hr, decide_true, Bool.true_and, ite_true]
    | succ j =>
      have hj := hw j (by omega)
      rw [show pa + (j + 1) = pa + 1 + j by omega, hj]
      apply congrArg some
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        hr, decide_true, Bool.true_and]
      have hge : ¬ (8 * (j + 1) + r < 8) := by omega
      simp only [hge, ite_false, show 8 * (j + 1) + r - 8 = 8 * j + r by omega]

private theorem exists_readPost_of_backed {u : State} {r : Translate.Result} {ee : Bool} {k : Nat}
    {alt : Translate.Alt} {pa : Nat} {a : Translate.Attrs} {g p : Bool}
    (halt : alt ∈ r.alts) (hok : alt.outcome = .ok pa a g p)
    (hbk : ∀ i < k, ((Translate.applyUpdate ee u.mem alt.update).get? (pa + i)).isSome) :
    ∃ low : BitVec (k * 8),
      ReadPost u r ee k low { u with mem := Translate.applyUpdate ee u.mem alt.update } := by
  obtain ⟨low, hlow⟩ := exists_bv_of_backed (Translate.applyUpdate ee u.mem alt.update) pa k hbk
  exact ⟨low, alt, halt, pa, a, g, p, hok, rfl, rfl, hlow, rfl, rfl, rfl, rfl⟩

private theorem memWrite2_common
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair : Bool) (v : BitVec (n * 8))
    (hSc : Translate.InScope u va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hWr : acc.write = true) (hRcw : acc.rcw = false)
    (hMem : MemPremises u) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true → n = 8 ∨ n = 16) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set__2 va n acc pair false v u) := by
  have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hFetchFalse : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => by
    unfold Translate.accessOf; rcases hTy with h | h <;> rw [h] <;> rfl
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  have hRes := hCS.memSet2_normal_or_taken (Inv := Inv) (Done := ExcTakenDone W sX) pair v
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht.1)
    hSc hTy hWr hRcw hSc.plain.2.2.2.1 hSc.plain.1 hMem hI.1.1.2.1.1.2.1 hn hp8
    (fun t addr k al ⟨hrt, hTIt⟩ hk hqk => by
      obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hrt hTIt addr acc
        hSc.el0 hSc.nonsecure hTy hSc.plain
      have hcfgU : Translate.cfgAt u addr = some c' := hFT.cfgAt_some_of_regs hSc'.cfg hrt.symm
      have hcfgX : Translate.cfgAt sX addr = some c' := (hI.1.1.2.2.2.2.1 addr).symm.trans hcfgU
      refine ⟨c', hSc', fun alt halt => ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩,
        fun pa attrs ng gp hok => ?_⟩⟩
      obtain ⟨hmm, hlt, _⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hrt hTIt hSc'.cfg
        (hFetchFalse al) hk hqk alt halt pa attrs ng gp hok
      refine ⟨hmm, hlt, page_of_quantity' hk hqk halt hok, fun m' hdiff hdom => ⟨hrt, ?_⟩⟩
      have hMid := takenInv_of_alt hTIt hcfgX halt
      obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hTIt hcfgX _).2 alt halt pa attrs ng gp hok
      exact takenInv_page' hB hMid hcfgX (hFetchFalse al) hWr h0 ho0 rfl hdiff hdom)
    (fun addr fault before ⟨hrb, hTIb⟩ hsh hdata =>
      excTakenDone_of_dataAbort' hW ha64 hI addr fault hrb hTIb hsh hdata)
    (fun addr before ⟨hrb, hTIb⟩ =>
      excTakenDone_of_alignmentAbort' hW ha64 hI addr acc hrb hTIb hSc.plain.2.2.2.1 hNotFetch)
  rcases hRes with ⟨t, hok, hrt, hTIt⟩ | ⟨tE, herr, hDone⟩
  · rw [hok]; exact execInvW_of_sameRegs_takenInv' hI hrt hTIt
  · exact runOK2_of_taken herr hDone

private theorem memWrite1_common
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair : Bool) (v : BitVec (n * 8))
    (hSc : Translate.InScope u va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hWr : acc.write = true) (hRcw : acc.rcw = false)
    (hMem : MemPremises u) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true → n = 8 ∨ n = 16) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set__1 va n acc pair v u) := by
  have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hFetchFalse : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => by
    unfold Translate.accessOf; rcases hTy with h | h <;> rw [h] <;> rfl
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  have hRes := hCS.memSet1_normal_or_taken (Inv := Inv) (Done := ExcTakenDone W sX) pair v
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht.1)
    hSc hTy hWr hRcw hSc.plain.2.2.2.1 hSc.plain.1 hMem hI.1.1.2.1.1.2.1 hn hp8
    (fun t addr k al ⟨hrt, hTIt⟩ hk hqk => by
      obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hrt hTIt addr acc
        hSc.el0 hSc.nonsecure hTy hSc.plain
      have hcfgU : Translate.cfgAt u addr = some c' := hFT.cfgAt_some_of_regs hSc'.cfg hrt.symm
      have hcfgX : Translate.cfgAt sX addr = some c' := (hI.1.1.2.2.2.2.1 addr).symm.trans hcfgU
      refine ⟨c', hSc', fun alt halt => ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩,
        fun pa attrs ng gp hok => ?_⟩⟩
      obtain ⟨hmm, hlt, _⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hrt hTIt hSc'.cfg
        (hFetchFalse al) hk hqk alt halt pa attrs ng gp hok
      refine ⟨hmm, hlt, page_of_quantity' hk hqk halt hok, fun m' hdiff hdom => ⟨hrt, ?_⟩⟩
      have hMid := takenInv_of_alt hTIt hcfgX halt
      obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hTIt hcfgX _).2 alt halt pa attrs ng gp hok
      exact takenInv_page' hB hMid hcfgX (hFetchFalse al) hWr h0 ho0 rfl hdiff hdom)
    (fun addr fault before ⟨hrb, hTIb⟩ hsh hdata =>
      excTakenDone_of_dataAbort' hW ha64 hI addr fault hrb hTIb hsh hdata)
    (fun addr before ⟨hrb, hTIb⟩ =>
      excTakenDone_of_alignmentAbort' hW ha64 hI addr acc hrb hTIb hSc.plain.2.2.2.1 hNotFetch)
  rcases hRes with ⟨t, hok, hrt, hTIt⟩ | ⟨tE, herr, hDone⟩
  · rw [hok]; exact execInvW_of_sameRegs_takenInv' hI hrt hTIt
  · exact runOK2_of_taken herr hDone

private theorem readBacked_to_isSome {k pa : Nat} {t : State}
    (h : Kit.Closure.UserOnly.ReadBacked k pa t) :
    ∀ i < k, (t.mem.get? (pa + i)).isSome := fun i hi => by
  obtain ⟨b, hb⟩ := h i hi; rw [hb]; rfl

private theorem isAligned_eq_isAligned1_cs
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    (va : BitVec 64) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) :
    isAligned va k = IsAligned__1 va (k : Int) := by
  cases h : isAligned va k
  · exact (hSU.isAligned1_false va k hk h).symm
  · exact (hSPr.isAligned1_of va k (by omega) (by unfold isAligned at h; simpa using h)).symm

private theorem isAligned_eq_isAligned1_half
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    (va : BitVec 64) (n : Nat) (hn : n = 8 ∨ n = 16) :
    isAligned va (n / 2) = IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) := by
  rcases hn with rfl | rfl
  · exact isAligned_eq_isAligned1_cs va 4 (by decide)
  · exact isAligned_eq_isAligned1_cs va 8 (by decide)

private theorem memRead_dispatch
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair : Bool) (useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      n = 8 ∨ n = 16)
    {Inv : State → Prop}
    (hInv0 : Inv u)
    (hInvCongr : ∀ t1 t2, Inv t1 → t1.regs = t2.regs → t1.mem = t2.mem → t1.tags = t2.tags → Inv t2)
    (hInvOut : ∀ t, Inv t → t.regs = u.regs ∧ TakenInv sX t)
    (hChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ReadChunkCase u va n acc pair addr k aligned t →
      ∃ c' : Translate.Cfg, Translate.InScope t addr acc c' ∧
        (∀ alt ∈ (Translate.translate c' (Translate.memOf t) (Translate.accessOf acc aligned)
          addr).alts,
          Inv { t with mem := Translate.applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, Translate.isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            ∀ i < k, ((Translate.applyUpdate c'.ee t.mem alt.update).get? (pa + i)).isSome)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hAb := fun (addr : BitVec 64) (fault : FaultRecord) (before : State) (hIb : Inv before)
      (hsh : TranslationFaultShape fault) (hdata : (fault.access.acctype == .AccessType_IFETCH) =
        false) =>
    excTakenDone_of_dataAbort' hW ha64 hI addr fault (hInvOut before hIb).1 (hInvOut before hIb).2
      hsh hdata
  have hAlAb := fun (addr : BitVec 64) (before : State) (hIb : Inv before) =>
    excTakenDone_of_alignmentAbort' hW ha64 hI addr acc (hInvOut before hIb).1 (hInvOut before
      hIb).2
      hSc.plain.2.2.2.1 hNotFetch
  cases useRead0
  · simp only [Bool.false_eq_true, ite_false]
    rcases hCS.memRead1_normal_or_taken (Inv := Inv) (Done := ExcTakenDone W sX) pair
        hInv0 hInvCongr (fun t ht => (hInvOut t ht).1) hSc hTy hRcw hSc.plain.2.2.2.1 hMem
        hI.1.1.2.1.1.2.1 hn hp8 hChunk hAb hAlAb with
      ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
    · rw [hok]; exact execInvW_of_sameRegs_takenInv' hI (hInvOut t hIt).1 (hInvOut t hIt).2
    · exact runOK2_of_taken herr hDone
  · simp only [ite_true]
    cases pair
    · simp only [ite_true]
      rcases hCS.memRead_normal_or_taken (Inv := Inv) (Done := ExcTakenDone W sX)
          hInv0 hInvCongr (fun t ht => (hInvOut t ht).1) hSc hTy hRcw hSc.plain.2.2.2.1 hMem
          hI.1.1.2.1.1.2.1 hn hChunk hAb hAlAb with
        ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
      · rw [hok]; exact execInvW_of_sameRegs_takenInv' hI (hInvOut t hIt).1 (hInvOut t hIt).2
      · exact runOK2_of_taken herr hDone
    · simp only [Bool.true_eq_false, ite_false]
      rcases hCS.memRead1_normal_or_taken (Inv := Inv) (Done := ExcTakenDone W sX) true
          hInv0 hInvCongr (fun t ht => (hInvOut t ht).1) hSc hTy hRcw hSc.plain.2.2.2.1 hMem
          hI.1.1.2.1.1.2.1 hn hp8 hChunk hAb hAlAb with
        ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
      · rw [hok]; exact execInvW_of_sameRegs_takenInv' hI (hInvOut t hIt).1 (hInvOut t hIt).2
      · exact runOK2_of_taken herr hDone

private theorem crossing_inv_step
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    {W : Footprint} {sX u t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : ExecInvW W sX u)
    (hScAll : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (hTI : TakenInv sX t)
    (hCr : CrossingReadMemory u c acc va n t.mem)
    (hWk : WalkUpdated c acc va n u.mem t.mem)
    {j : Nat} (hj : j < n) {aligned : Bool} {alt : Translate.Alt}
    (halt : alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
      (va + BitVec.ofNat 64 j)).alts) :
    let m' := Translate.applyUpdate c.ee t.mem alt.update
    TakenInv sX { t with mem := m' } ∧
    CrossingReadMemory u c acc va n m' ∧
    WalkUpdated c acc va n u.mem m' := by
  have hcfgX : ∀ i < n, Translate.cfgAt sX (va + BitVec.ofNat 64 i) = some c := fun i hi =>
    (hI.1.1.2.2.2.2.1 _).symm.trans (hScAll i hi).cfg
  have hTI' : TakenInv sX { t with mem := Translate.applyUpdate c.ee t.mem alt.update } :=
    takenInv_of_alt hTI (hcfgX j hj) halt
  have hCr' : CrossingReadMemory u c acc va n (Translate.applyUpdate c.ee t.mem alt.update) := by
    unfold CrossingReadMemory
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · have h1 := (takenInv_translate' hTI' (hcfgX i hi) (Translate.accessOf acc true)).1
      have h2 := (takenInv_translate' hI.1.1.2.2.2.2.2 (hcfgX i hi) (Translate.accessOf acc true)).1
      exact h1.trans h2.symm
    · have h1 := hCr.2 a ha
      rw [← Std.ExtHashMap.get?_eq_getElem?] at h1 ⊢
      exact applyUpdate_isSome_cs c.ee t.mem alt.update a h1
  have hWk' : WalkUpdated c acc va n u.mem (Translate.applyUpdate c.ee t.mem alt.update) :=
    fun P h0 hst => hst _ _ (hWk P h0 hst) ⟨aligned, j, hj, alt, halt, rfl⟩
  exact ⟨hTI', hCr', hWk'⟩

private theorem memRead_byteCross_core
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hScAll : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hNotAl : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) = false)
    (hNotQ : ¬ inQuantity16 va n)
    (hLanes : ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      CrossingReadMemory u c acc va n t.mem →
      WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa
              { t with mem := Translate.applyUpdate c.ee t.mem alt.update }) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  have hn5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by rcases hn with h | h | h | h <;> omega
  let Inv (t : State) : Prop :=
    t.regs = u.regs ∧ TakenInv sX t ∧
      CrossingReadMemory u c acc va n t.mem ∧ WalkUpdated c acc va n u.mem t.mem
  refine memRead_dispatch (Inv := Inv) hW ha64 hI pair useRead0 hSc hTy hRcw hMem hn5
    (fun _ hq => (hNotQ hq).elim)
    ⟨rfl, hI.1.1.2.2.2.2.2, ⟨fun _ _ => rfl, fun _ h => h⟩, fun _ h0 _ => h0⟩
    (fun t1 t2 ⟨hr1, hti1, hcr1, hwk1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1,
        hm12 ▸ hcr1, hm12 ▸ hwk1⟩)
    (fun t ht => ⟨ht.1, ht.2.1⟩)
    (fun t addr k aligned ⟨hrt, hTIt, hCrt, hWkt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single hq => exact (hNotQ hq).elim
  | simdLo hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | simdHi hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | pairLo hPair _ _ _ hAlHalf =>
    rcases hPair with rfl; simp only [ite_true] at hNotAl
    exact absurd (hNotAl.symm.trans hAlHalf) Bool.false_ne_true
  | pairHi hPair _ _ _ hAlHalf =>
    rcases hPair with rfl; simp only [ite_true] at hNotAl
    exact absurd (hNotAl.symm.trans hAlHalf) Bool.false_ne_true
  | straddle0 _ _ _ _ hAl hAddr hK hMemEq =>
    subst addr; subst k
    have h0lt : 0 < n := by omega
    have hSc0 := inScope_of_regs_mem_cs hSc hrt hMemEq
    refine ⟨c, hSc0, fun alt halt => ?_⟩
    have halt0 : alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 0)).alts := by simpa using halt
    obtain ⟨hTI', hCr', hWk'⟩ := crossing_inv_step hI hScAll hTIt hCrt hWkt h0lt halt0
    refine ⟨⟨hrt, hTI', hCr', hWk'⟩, fun pa attrs ng gp hok => ?_⟩
    obtain ⟨hmm, hlt, hrb⟩ := hLanes 0 h0lt aligned t hrt hCrt hWkt alt halt0 pa attrs ng gp hok
    exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩
  | straddleI _ _ _ _ hK j hj0 hj hAddr =>
    subst k; subst addr
    have hAddrEq : BitVec.addInt va (j : Int) = va + BitVec.ofNat 64 j := hSP.addInt_natCast va j
    rw [hAddrEq]
    have hScJ : Translate.InScope t (va + BitVec.ofNat 64 j) acc c :=
      hSP.inScope_transport (hScAll j hj) hrt (hCrt.1 j hj) (fun x hx => by
        rw [Std.ExtHashMap.get?_eq_getElem?] at hx ⊢
        exact hCrt.2 x hx)
    refine ⟨c, hScJ, fun alt halt => ?_⟩
    obtain ⟨hTI', hCr', hWk'⟩ := crossing_inv_step hI hScAll hTIt hCrt hWkt hj halt
    refine ⟨⟨hrt, hTI', hCr', hWk'⟩, fun pa attrs ng gp hok => ?_⟩
    obtain ⟨hmm, hlt, hrb⟩ := hLanes j hj aligned t hrt hCrt hWkt alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩

private theorem memRead_fault0_core
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hFault : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hNotAl : pair = true →
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) = false)
    (hNotQ : ¬ inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  refine memRead_dispatch hW ha64 hI pair useRead0 hSc hTy hRcw hMem hn
    (fun _ hq => (hNotQ hq).elim)
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht)
    (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single hq => exact (hNotQ hq).elim
  | simdLo hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | simdHi hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | pairLo hPair _ _ _ hAlHalf =>
    have hna := hNotAl hPair; rcases hPair with rfl; simp only [ite_true] at hna
    exact absurd (hna.symm.trans hAlHalf) Bool.false_ne_true
  | pairHi hPair _ _ _ hAlHalf =>
    have hna := hNotAl hPair; rcases hPair with rfl; simp only [ite_true] at hna
    exact absurd (hna.symm.trans hAlHalf) Bool.false_ne_true
  | straddle0 _ _ _ _ _ hAddr _ hMemEq =>
    subst addr
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    obtain ⟨kind, level, hf⟩ := hFault (Translate.memOf t) aligned alt halt
    rw [hok] at hf; cases hf
  | straddleI _ _ _ _ _ _ _ _ _ c0 hSc0 alt0 hAlt0 pa0 a0 g0 p0 hOk0 =>
    have hcEq : c0 = c := Option.some.inj (hSc0.cfg.symm.trans hSc.cfg)
    subst c0
    obtain ⟨kind, level, hf⟩ := hFault (Translate.memOf u) false alt0 hAlt0
    rw [hOk0] at hf; cases hf

private theorem memRead_simdHalves_core
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hLoad : DataLoadAcc acc) (hAs : acc.acctype = .AccessType_ASIMD)
    (hMem : MemPremises u) (h8 : va.toNat % 8 = 0)
    (h1 : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          Kit.Closure.UserOnly.ReadBacked 8 pa
            { u with mem := Translate.applyUpdate c.ee u.mem alt.update })
    (h2 : ∀ low t, ReadPost u (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              Kit.Closure.UserOnly.ReadBacked 8 pa
                { t with mem := Translate.applyUpdate c.ee t.mem alt.update }) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (if useRead0 then (if pair = false then Mem_read va 16 acc u else Mem_read__1 va 16 acc pair
        u)
       else Mem_read__1 va 16 acc pair u) := by
  have hSimdTrue : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) =
    true := by
    rw [hAs, show (8 : Int) = ((8 : Nat) : Int) from rfl,
      hSPr.isAligned1_of va 8 (by omega) h8]
    rfl
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  refine memRead_dispatch hW ha64 hI pair useRead0 hSc hLoad.data hLoad.plain.2.2 hMem
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ _ _ _ => Or.inr rfl)
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht)
    (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | pairLo _ _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | pairHi _ _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | straddle0 _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | straddleI _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | simdLo _ _ _ hAddr hK hMemEq hAl =>
    subst addr; subst k; subst hAl
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    have hmEq : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hMemEq]
    rw [hmEq] at halt
    obtain ⟨hmm, hlt, hrb⟩ := h1 alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, by
      have hrb' := readBacked_to_isSome hrb
      simpa only [hMemEq] using hrb'⟩
  | simdHi _ _ _ hAddr hK hAl c1 hSc1 alt1 hAlt1 pa1 a1 g1 p1 hOk1 hMemEq hBk1 =>
    subst addr; subst k; subst hAl
    have hcEq : c1 = c := Option.some.inj (hSc1.cfg.symm.trans hSc.cfg)
    subst c1
    have hBk1' : ∀ i < 8,
      ((Translate.applyUpdate c.ee u.mem alt1.update).get? (pa1 + i)).isSome := by
      simpa only [hMemEq] using hBk1
    obtain ⟨low, hRP⟩ := exists_readPost_of_backed hAlt1 hOk1 hBk1'
    obtain ⟨hSc2, hRes2⟩ :=
      h2 low { u with mem := Translate.applyUpdate c.ee u.mem alt1.update } hRP
    have hSc2t : Translate.InScope t (BitVec.addInt va 8) acc c :=
      inScope_of_regs_mem_cs hSc2 hrt hMemEq
    have hcfgU2 : Translate.cfgAt u (BitVec.addInt va 8) = some c
      := hFT.cfgAt_some_of_regs hSc2.cfg rfl
    have hcfgX2 : Translate.cfgAt sX (BitVec.addInt va 8) = some c :=
      (hI.1.1.2.2.2.2.1 _).symm.trans hcfgU2
    refine ⟨c, hSc2t, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX2 halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    have hmEq : Translate.memOf t =
        Translate.memOf { u with mem := Translate.applyUpdate c.ee u.mem alt1.update } := by
      unfold Translate.memOf; rw [hMemEq]
    rw [hmEq] at halt
    obtain ⟨hmm, hlt, hrb⟩ := hRes2 alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, by
      have hrb' := readBacked_to_isSome hrb
      simpa only [hMemEq] using hrb'⟩

private theorem memRead_single_core
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hInQ : inQuantity16 va n)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      n = 8 ∨ n = 16)
    (hOk : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va
        (if pair then Int.toNatChecked ((n : Int).ediv 2) else n))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  refine memRead_dispatch hW ha64 hI pair useRead0 hSc hTy hRcw hMem hn hp8
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht)
    (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single _ _ hAddr hK hMemEq hAl =>
    subst addr; subst k; subst hAl
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    have hmEq : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hMemEq]
    rw [hmEq] at halt
    obtain ⟨hmm, hlt, hbk⟩ := hOk alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, by simpa only [hMemEq] using hbk⟩
  | simdLo hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | simdHi hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | pairLo _ hnq => exact (hnq hInQ).elim
  | pairHi _ hnq => exact (hnq hInQ).elim
  | straddle0 hnq => exact (hnq hInQ).elim
  | straddleI hnq => exact (hnq hInQ).elim

/-- D1029: proves `CallSubDispatchers` (all 9 fields), closing the final open leaf in
`S3V2LeavesRemaining`! -/
theorem callSub_proved
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts] :
    CallSubDispatchers where
  execInvW_same := fun hr hm ht hI =>
    execInvW_of_sameRegs_takenInv' hI hr (takenInv_congr' hm ht hI.1.1.2.2.2.2.2)

  exc := by
    intro W hW sX u ha64 hI e hP
    cases e with
    | alignmentAbort va acc =>
      obtain ⟨tE, hAb, hDone⟩ :=
        excTakenDone_of_alignmentAbort' hW ha64 hI va acc rfl hI.1.1.2.2.2.2.2 hP.1 hP.2
      exact runOK2_of_taken (show (Call.exc (.alignmentAbort va acc)).run u = _ from hAb) hDone
    | _ =>
      have hEd : EdscrPreserved12 := fun el' rec ret off s t' hel' hc hq hNoBrbe hrun =>
        hEl3.takeException_preserves_edscr el' rec ret off s t'
          (hel'.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hc hq hNoBrbe hrun
      have hReady := (cycleExecReady_iff u).1 hI.1.1.1
      have hRes := hCS.exc_step hEd hI.1.1.1 hI.1.1.2.1.1.1 hI.1.1.2.1.1.2.1
        hReady.2.1 hI.1.1.2.1.1.2.2 hI.1.1.2.1.1.1.2.2.2.2.2.2.1 hI.1.1.2.1.2 _
        (fun _ _ h => by cases h) hP
      rcases hRes with ⟨t, hok, hr, hm, ht⟩ | ⟨tE, herr, el, rec, ret, off, mid,
          hel12, hmr, hmm, hmt, hEL, hEl2, hRec, hNotFar, hEdF⟩
      · rw [hok]
        exact execInvW_of_sameRegs_takenInv' hI hr (takenInv_congr' hm ht hI.1.1.2.2.2.2.2)
      · exact runOK2_of_taken herr
          (IsaWitness.Cycle.Proof.S3V2.DcVaLeaves.excTakenDone_of_receipt12_ret hW ha64 hI rfl rfl
          hI.1.1.2.2.2.2.2 hmr hmm hmt hel12 hEL hEl2
          (fun hf => absurd hf (by rw [hNotFar]; decide)) hRec hEdF)

  memRead := by
    intro W hW sX u ha64 hI va n acc hP
    rcases hP with
      ⟨c, hSc, hNotSimd, hn, hLoad, _, hInQ, hMem, _, hOk⟩ |
      ⟨c, hSc, hScAll, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ, hLanes⟩ |
      ⟨c, hSc, hNotSimd, hLoad, _, hn, hMem, _, hOkInQ, hScAll, hLanes⟩ |
      ⟨c, hSc, hGpr, hExcl, hRcw, hMem, _, hn, hOkInQ⟩ |
      ⟨rfl, c, hSc, hLoad, hAs, hMem, h8, _, _, h1, h2⟩ |
      ⟨rfl, c, h16, _, hSc, hLoad, hAs, hMem, _, h1, h2⟩ |
      ⟨c, hSc, hFault, hNotSimd, hLoad, hMem, hn, hNotQ⟩
    · exact memRead_single_core hW ha64 hI false true hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
        hn hInQ (fun h => by cases h) hOk
    · exact memRead_byteCross_core hW ha64 hI false true hSc hScAll hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn hNotAl hNotQ hLanes
    · by_cases hInQ : inQuantity16 va n
      · exact memRead_single_core hW ha64 hI false true hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
          hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
            obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
            exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
      · have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
          rcases hn with rfl | h | h | h | h
          · exact (hInQ (hSP.inQuantity16_of (by omega) (by omega))).elim
          all_goals omega
        have hNotAl : IsAligned__1 va (n : Int) = false := by
          apply hSU.isAligned1_false va n hn
          cases ha : isAligned va n
          · rfl
          · exact (hInQ (hSP.inQuantity16_of_aligned hn ha)).elim
        exact memRead_byteCross_core hW ha64 hI false true hSc (hScAll hInQ) hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn2 hNotAl hInQ (hLanes hInQ)
    · have hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false :=
        by
        rw [hGpr]; rfl
      by_cases hInQ : inQuantity16 va n
      · exact memRead_single_core hW ha64 hI false true hSc hNotSimd (.inl hGpr) hRcw hMem
          hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
            obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
            exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
      · let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
        exact memRead_dispatch hW ha64 hI false true hSc (.inl hGpr) hRcw hMem hn
          (fun h => by cases h) ⟨rfl, hI.1.1.2.2.2.2.2⟩
          (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
            ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
          (fun t ht => ht)
          (fun _ _ _ _ _ _ _ hrc => by
            cases hrc with
            | single hq => exact (hInQ hq).elim
            | simdLo hAs => rw [hGpr] at hAs; cases hAs
            | simdHi hAs => rw [hGpr] at hAs; cases hAs
            | pairLo hp => cases hp
            | pairHi hp => cases hp
            | straddle0 _ _ hne => rw [hExcl] at hne; cases hne
            | straddleI _ _ hne => rw [hExcl] at hne; cases hne)
    · exact memRead_simdHalves_core hW ha64 hI false true hSc hLoad hAs hMem h8 h1 h2
    · exact memRead_simdHalves_core hW ha64 hI false true hSc hLoad hAs hMem (by omega) h1 h2
    · exact memRead_fault0_core hW ha64 hI false true hSc hFault hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn (fun h => by cases h) hNotQ

  memReadP := by
    intro W hW sX u ha64 hI va n acc pair hP
    rcases hP with
      ⟨c, hSc, hNotSimd, hn, hPair8, hLoad, _, hInQ, hMem, _, hOk⟩ |
      ⟨c, hSc, hScAll, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ, hLanes⟩ |
      ⟨rfl, c, hSc, hLoad, hAs, hMem, h8, _, _, h1, h2⟩ |
      ⟨rfl, c, hSc, hLoad, hMem, hn8, hAlHalf, hNotQ, hNotSimd, _, h1, h2⟩ |
      ⟨c, hSc, hFault, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ⟩ |
      ⟨rfl, _, hRP0⟩ |
      ⟨rfl, c, hSc, hNotSimd, hLoad, hOrd, hn, hMem, _, hNotAlIf, hOkInQ, hScAll, hLanes⟩ |
      ⟨rfl, c, hSc, hFault, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ⟩
    · refine memRead_single_core hW ha64 hI pair false hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
        hn hInQ (fun hp _ _ _ => hPair8 hp) ?_
      have hAlEq : isAligned va (if pair then n / 2 else n) =
          IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) := by
        cases pair
        · simp only [Bool.false_eq_true, ite_false]
          exact isAligned_eq_isAligned1_cs va n hn
        · simp only [ite_true]
          exact isAligned_eq_isAligned1_half va n (hPair8 rfl)
      rwa [← hAlEq]
    · exact memRead_byteCross_core hW ha64 hI pair false hSc hScAll hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn hNotAl hNotQ hLanes
    · exact memRead_simdHalves_core hW ha64 hI pair false hSc hLoad hAs hMem h8 h1 h2
    · have hn5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by rcases hn8 with rfl | rfl <;> omega
      have hAl1 : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true := by
        rw [← isAligned_eq_isAligned1_half va n hn8]; exact hAlHalf
      have hHalfEq : Int.toNatChecked ((n : Int).ediv 2) = readHalf n := by
        rcases hn8 with rfl | rfl <;> rfl
      let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
      refine memRead_dispatch hW ha64 hI true false hSc hLoad.data hLoad.plain.2.2 hMem hn5
        (fun _ _ _ _ => hn8) ⟨rfl, hI.1.1.2.2.2.2.2⟩
        (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
          ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
        (fun t ht => ht)
        (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
      cases hrc with
      | single hq => exact (hNotQ hq).elim
      | simdLo hAs hN h8 =>
        have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
          rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
            hSPr.isAligned1_of va 8 (by omega) h8]; rfl
        exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
      | simdHi hAs hN h8 =>
        have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
          rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
            hSPr.isAligned1_of va 8 (by omega) h8]; rfl
        exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
      | straddle0 _ _ _ hna =>
        simp only [ite_true] at hna
        exact absurd (hna.symm.trans hAl1) Bool.false_ne_true
      | straddleI _ _ _ hna =>
        simp only [ite_true] at hna
        exact absurd (hna.symm.trans hAl1) Bool.false_ne_true
      | pairLo _ _ _ hAl _ hAddr hK hMemEq =>
        subst aligned; subst addr; subst k
        have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
        refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
          ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
        have hmEq : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hMemEq]
        rw [hmEq] at halt
        obtain ⟨hmm, hlt, hrb⟩ := h1 alt halt pa attrs ng gp hok
        rw [hHalfEq]
        exact ⟨hmm, hlt, by have := readBacked_to_isSome hrb; simpa only [hMemEq] using this⟩
      | pairHi _ _ _ hAl _ hAddr hK c1 hSc1 alt1 hAlt1 pa1 a1 g1 p1 hOk1 hMemEq hBk1 =>
        subst aligned; subst addr; subst k
        have hcEq : c1 = c := Option.some.inj (hSc1.cfg.symm.trans hSc.cfg)
        subst c1
        have hBk1' : ∀ i < readHalf n,
            ((Translate.applyUpdate c.ee u.mem alt1.update).get? (pa1 + i)).isSome := by
          rw [← hHalfEq]; simpa only [hMemEq] using hBk1
        obtain ⟨low, hRP⟩ := exists_readPost_of_backed hAlt1 hOk1 hBk1'
        obtain ⟨hSc2, hRes2⟩ := h2 low { u with
          mem := Translate.applyUpdate c.ee u.mem alt1.update } hRP
        rw [hHalfEq]
        have hSc2t := inScope_of_regs_mem_cs hSc2 hrt hMemEq
        have hcfgX2 : Translate.cfgAt sX (BitVec.addInt va (readHalf n)) = some c :=
          (hI.1.1.2.2.2.2.1 _).symm.trans (hFT.cfgAt_some_of_regs hSc2.cfg rfl)
        refine ⟨c, hSc2t, fun alt halt =>
          ⟨⟨hrt, takenInv_of_alt hTIt hcfgX2 halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
        have hmEq : Translate.memOf t =
            Translate.memOf { u with mem := Translate.applyUpdate c.ee u.mem alt1.update } := by
          unfold Translate.memOf; rw [hMemEq]
        rw [hmEq] at halt
        obtain ⟨hmm, hlt, hrb⟩ := hRes2 alt halt pa attrs ng gp hok
        exact ⟨hmm, hlt, by have := readBacked_to_isSome hrb; simpa only [hMemEq] using this⟩
    · have hn5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by rcases hn with h | h | h | h <;> omega
      exact memRead_fault0_core hW ha64 hI pair false hSc hFault hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn5 (fun _ => hNotAl) hNotQ
    · -- pair = false ∧ MemReadPremise u va n acc
      rcases hRP0 with
        ⟨c, hSc, hNotSimd, hn, hLoad, _, hInQ, hMem, _, hOk⟩ |
        ⟨c, hSc, hScAll, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ, hLanes⟩ |
        ⟨c, hSc, hNotSimd, hLoad, _, hn, hMem, _, hOkInQ, hScAll, hLanes⟩ |
        ⟨c, hSc, hGpr, hExcl, hRcw, hMem, _, hn, hOkInQ⟩ |
        ⟨rfl, c, hSc, hLoad, hAs, hMem, h8, _, _, h1, h2⟩ |
        ⟨rfl, c, h16, _, hSc, hLoad, hAs, hMem, _, h1, h2⟩ |
        ⟨c, hSc, hFault, hNotSimd, hLoad, hMem, hn, hNotQ⟩
      · exact memRead_single_core hW ha64 hI false false hSc hNotSimd hLoad.data hLoad.plain.2.2
          hMem
          hn hInQ (fun h => by cases h) hOk
      · exact memRead_byteCross_core hW ha64 hI false false hSc hScAll hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn hNotAl hNotQ hLanes
      · by_cases hInQ : inQuantity16 va n
        · exact memRead_single_core hW ha64 hI false false hSc hNotSimd hLoad.data hLoad.plain.2.2
            hMem
            hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
              obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
              exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
        · have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
            rcases hn with rfl | h | h | h | h
            · exact (hInQ (hSP.inQuantity16_of (by omega) (by omega))).elim
            all_goals omega
          have hNotAl : IsAligned__1 va (n : Int) = false := by
            apply hSU.isAligned1_false va n hn
            cases ha : isAligned va n
            · rfl
            · exact (hInQ (hSP.inQuantity16_of_aligned hn ha)).elim
          exact memRead_byteCross_core hW ha64 hI false false hSc (hScAll hInQ) hNotSimd hLoad.data
            hLoad.plain.2.2 hMem hn2 hNotAl hInQ (hLanes hInQ)
      · have hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
          := by
          rw [hGpr]; rfl
        by_cases hInQ : inQuantity16 va n
        · exact memRead_single_core hW ha64 hI false false hSc hNotSimd (.inl hGpr) hRcw hMem
            hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
              obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
              exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
        · let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
          exact memRead_dispatch hW ha64 hI false false hSc (.inl hGpr) hRcw hMem hn
            (fun h => by cases h) ⟨rfl, hI.1.1.2.2.2.2.2⟩
            (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
              ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
            (fun t ht => ht)
            (fun _ _ _ _ _ _ _ hrc => by
              cases hrc with
              | single hq => exact (hInQ hq).elim
              | simdLo hAs => rw [hGpr] at hAs; cases hAs
              | simdHi hAs => rw [hGpr] at hAs; cases hAs
              | pairLo hp => cases hp
              | pairHi hp => cases hp
              | straddle0 _ _ hne => rw [hExcl] at hne; cases hne
              | straddleI _ _ hne => rw [hExcl] at hne; cases hne)
      · exact memRead_simdHalves_core hW ha64 hI false false hSc hLoad hAs hMem h8 h1 h2
      · exact memRead_simdHalves_core hW ha64 hI false false hSc hLoad hAs hMem (by omega) h1 h2
      · exact memRead_fault0_core hW ha64 hI false false hSc hFault hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn (fun h => by cases h) hNotQ
    · -- pair = true ∧ ordered (acqsc || acqpc || relsc = true)
      have hSpecTrue : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) =
        true := by
        cases h1 : acc.acqsc <;> cases h2 : acc.acqpc <;> cases h3 : acc.relsc <;>
          simp_all
      by_cases hInQ : inQuantity16 va n
      · exact memRead_single_core hW ha64 hI true false hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
          hn hInQ (fun _ _ _ hns => absurd (hns.symm.trans hSpecTrue) Bool.false_ne_true)
          (fun alt halt pa attrs ng gp hok => by
            obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
            exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
      · have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
          rcases hn with rfl | h | h | h | h
          · exact (hInQ (hSP.inQuantity16_of (by omega) (by omega))).elim
          all_goals omega
        exact memRead_byteCross_core hW ha64 hI true false hSc (hScAll hInQ) hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn2 (hNotAlIf hInQ) hInQ (hLanes hInQ)
    · exact memRead_fault0_core hW ha64 hI true false hSc hFault hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn (fun _ => hNotAl) hNotQ

  memWriteP := by
    intro W hW sX u ha64 hB hI va n acc pair v hP
    rcases hP with
      ⟨rfl, c, hSc, hAcc, hMem, _, hn, _, _, _, _⟩ |
      ⟨rfl, c, hSc, hAcc, _, hMem, hn8, _, _, _, _⟩ |
      ⟨rfl, c, hSc, hGpr, _, hRcw, hWr, hMem, _, hn, _⟩ |
      ⟨rfl, c, hSc, hAcc, _, hMem, hn8, _, _, _, _, _⟩ |
      ⟨rfl, c, hSc, _, hAcc, hMem, _, hn2, hNotAl, _, _, _⟩ |
      ⟨rfl, c, hSc, _, hAcc, hMem, _, hn2, hNotAl, _, _⟩
    · exact memWrite1_common hW ha64 hB hI false v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem hn (fun h => by cases h)
    · exact memWrite1_common hW ha64 hB hI true v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (by rcases hn8 with rfl | rfl <;> omega) (fun _ _ _ => hn8)
    · exact memWrite1_common hW ha64 hB hI false v hSc (.inl hGpr) hWr hRcw hMem hn
        (fun h => by cases h)
    · exact memWrite1_common hW ha64 hB hI true v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (by rcases hn8 with rfl | rfl <;> omega) (fun _ _ _ => hn8)
    · exact memWrite1_common hW ha64 hB hI true v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (by rcases hn2 with rfl | rfl | rfl | rfl <;> omega)
        (fun _ _ hal => by
          simp only [ite_true] at hNotAl
          exact absurd (hNotAl.symm.trans hal) Bool.false_ne_true)
    · exact memWrite1_common hW ha64 hB hI true v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (by rcases hn2 with rfl | rfl | rfl | rfl <;> omega)
        (fun _ _ hal => by
          simp only [ite_true] at hNotAl
          exact absurd (hNotAl.symm.trans hal) Bool.false_ne_true)

  memWritePO := by
    intro W hW sX u ha64 hB hI va n acc pair hi v hP
    rcases hP with
      ⟨rfl, rfl, c, hSc, hAcc, hMem, _, hn, _, _, _, _⟩ |
      ⟨rfl, rfl, c, hSc, hAcc, _, hMem, hn8, _, _, _, _⟩ |
      ⟨rfl, rfl, c, hSc, hAcc, _, hMem, hn8, _, _, _, _, _⟩ |
      ⟨rfl, c, hSc, _, hAcc, hMem, _, hn2, hNotAl, _, _, _⟩ |
      ⟨rfl, rfl, c, hSc, hAcc, hMem, _, _, _, _, _⟩
    · exact memWrite2_common hW ha64 hB hI false v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem hn (fun h => by cases h)
    · exact memWrite2_common hW ha64 hB hI true v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (by rcases hn8 with rfl | rfl <;> omega) (fun _ _ _ => hn8)
    · exact memWrite2_common hW ha64 hB hI true v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (by rcases hn8 with rfl | rfl <;> omega) (fun _ _ _ => hn8)
    · exact memWrite2_common hW ha64 hB hI pair v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (by rcases hn2 with rfl | rfl | rfl | rfl <;> omega)
        (fun hp _ hal => by
          simp only [hp, ite_true] at hNotAl
          exact absurd (hNotAl.symm.trans hal) Bool.false_ne_true)
    · exact memWrite2_common hW ha64 hB hI pair v hSc hAcc.gpr hAcc.write hAcc.plain.2.2.2.2.2
        hMem (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ _ _ => Or.inr rfl)

  memAtomic := by
    intro W hW sX u ha64 hB hI k va cmp op acc hP
    obtain ⟨n, rfl, c, hSc, hAt, hMem, hNoSO, hLE, hn, hChunks, hTags⟩ := hP
    have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [hAt.gpr]; rfl
    have hFetchFalse : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
      unfold Translate.accessOf; rw [hAt.gpr]; rfl
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    have hRes := hCS.memAtomic_step (Done := ExcTakenDone W sX) cmp op hSc hAt hMem hNoSO hLE hn
      hChunks
      (fun before hr hm ht =>
        excTakenDone_of_alignmentAbort' hW ha64 hI va acc hr
          (takenInv_congr' hm ht hI.1.1.2.2.2.2.2) hSc.plain.2.2.2.1 hNotFetch)
      (fun before alt fault halt hr hm ht hsh hacc => by
        have hTIb : TakenInv sX before :=
          takenInv_congr' (e := { u with mem := Translate.applyUpdate c.ee u.mem alt.update })
            hm ht (takenInv_of_alt hI.1.1.2.2.2.2.2 hcfgX halt)
        exact excTakenDone_of_dataAbort' hW ha64 hI va fault hr hTIb hsh
          (by rw [hacc]; exact hNotFetch))
    rcases hRes with
      ⟨old, final, hok, hr, hq, alt, halt, pa, attrs, nG, gp, hout, hmemCase⟩ |
      ⟨final, herr, hDone⟩
    · rw [hok]
      have htf : final.tags = u.tags := hTags old final hok
      have hMid := takenInv_of_alt hI.1.1.2.2.2.2.2 hcfgX halt
      have hTIf : TakenInv sX final := by
        rcases hmemCase with hm1 | ⟨v, hm2⟩
        · exact takenInv_congr' (e := { u with mem := Translate.applyUpdate c.ee u.mem alt.update })
            hm1 htf hMid
        · have hPage := page_of_quantity' hn hq halt hout
          obtain ⟨alt0, h0, ho0⟩ :=
            (takenInv_translate' hI.1.1.2.2.2.2.2 hcfgX _).2 alt halt pa attrs nG gp hout
          have hStep := takenInv_page' (e' := { u with
          mem := storeBytes (Translate.applyUpdate c.ee u.mem alt.update) pa v })
            hB hMid hcfgX hFetchFalse hAt.write h0 ho0 rfl
            (fun a ha => by
              apply Classical.byContradiction; intro hp; apply ha
              rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
              exact storeBytes_getElem?_out_cs _ pa v a fun i hi he => hp (he ▸ hPage i hi))
            (fun a ha => storeBytes_isSome_cs _ pa v a ha)
          exact takenInv_congr' (e := { u with
          mem := storeBytes (Translate.applyUpdate c.ee u.mem alt.update) pa v })
            hm2 htf hStep
      exact execInvW_of_sameRegs_takenInv' hI hr hTIf
    · exact runOK2_of_taken herr hDone

  setExclusive := by
    intro W hW hWd sX u ha64 hI va size hP
    obtain ⟨hMon, n, c, rfl, hn16, hSc, hMem, hSec⟩ := hP
    have hI' : ExecInvW W sX (monitorSetState u) := execInvW_setExclusiveMonitor' hWd hMon hI
    have hcfgX : Translate.cfgAt sX va = some c := (hI'.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    have hRes := hCS.setExclusive_step (Inv := ExecInvW W sX) (Done := ExcTakenDone W sX)
      hSc hMem hSec hn16
      (fun u' alt halt hr hm ht =>
        execInvW_of_sameRegs_takenInv' hI' hr
          (takenInv_congr' (e := { monitorSetState u with
          mem := Translate.applyUpdate c.ee (monitorSetState u).mem alt.update })
            hm ht (takenInv_of_alt hI'.1.1.2.2.2.2.2 hcfgX halt)))
      (fun before hr hm ht =>
        excTakenDone_of_alignmentAbort' hW ha64 hI' va (monitorAccess .MemOp_LOAD (monitorSetState
          u))
          hr (takenInv_congr' hm ht hI'.1.1.2.2.2.2.2) hSc.plain.2.2.2.1 (by rfl))
    rcases hRes with ⟨v, t, hok, hIt⟩ | ⟨final, herr, hDone⟩
    · exact show RunOK2 _ _ _ (AArch64_SetExclusiveMonitors va n u) by rw [hok]; exact hIt
    · exact runOK2_of_taken (show (Call.mem (.setExclusive va n)).run u = _ from herr) hDone

  exclusivePass := by
    intro W hW sX u ha64 hI va size hP
    obtain ⟨n, c, rfl, hn16, hSc, hMem, hSec⟩ := hP
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    have hRes := hCS.exclusivePass_step (Inv := ExecInvW W sX) (Done := ExcTakenDone W sX)
      hSc hMem hSec hn16
      (fun u' alt halt hr hm ht =>
        execInvW_of_sameRegs_takenInv' hI hr
          (takenInv_congr' (e := { u with mem := Translate.applyUpdate c.ee u.mem alt.update })
            hm ht (takenInv_of_alt hI.1.1.2.2.2.2.2 hcfgX halt)))
      (fun before hr hm ht =>
        excTakenDone_of_alignmentAbort' hW ha64 hI va (monitorAccess .MemOp_STORE u)
          hr (takenInv_congr' hm ht hI.1.1.2.2.2.2.2) hSc.plain.2.2.2.1 (by rfl))
      (fun u' alt fault halt hr hm ht hsh hacc => by
        have hTIb : TakenInv sX u' :=
          takenInv_congr' (e := { u with mem := Translate.applyUpdate c.ee u.mem alt.update })
            hm ht (takenInv_of_alt hI.1.1.2.2.2.2.2 hcfgX halt)
        exact excTakenDone_of_dataAbort' hW ha64 hI va fault hr hTIb hsh (by rw [hacc]; rfl))
    rcases hRes with ⟨v, t, hok, hIt⟩ | ⟨final, herr, hDone⟩
    · exact show RunOK2 _ _ _ (AArch64_ExclusiveMonitorsPass va n u) by rw [hok]; exact hIt
    · exact runOK2_of_taken (show (Call.mem (.exclusivePass va n)).run u = _ from herr) hDone

end IsaWitness.Std.Cycle.Proof.S3V2CallSub
