/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Proof.S3V2.StraddleWriteP
public import IsaWitness.Cycle.Proof.S3V2.WriteV2Base
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Interface.S3MemSet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- D903 (11/11): closes `S3V2Top.Leaves.memWrite_runOK2_of_writeV2`. -/
theorem memWrite_runOK2_of_writeV2_pf
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hMS : IsaWitness.ModelIface.Step.S3MemSet.Facts] :
    S3V2F.memWrite_runOK2_of_writeV2 := by
  intro W hW sX u ha64 hB hM hI va n acc v hq
  obtain ⟨hWd, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, hWr, _, _, hRcw, _, _⟩ := hq
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW' hI hEl hSs hTx
  have hPlain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
  obtain ⟨c, hSc⟩ := inScope_of_execInvW' hB hI va acc hEl0 hNs hTy hPlain
  have hNotNV2 : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hFetchFalse : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => by
    unfold Translate.accessOf; rcases hTy with h | h <;> rw [h] <;> rfl
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  have hRes := hMS.memSet_normal_or_taken (Inv := Inv) (Done := ExcTakenDone W sX) v
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht.1)
    hSc hTy hWr hRcw hLs hTx0 (memPremises_of_execInvW' hB hI hM) hI.1.1.2.1.1.2.1 hWd
    (bigEndian_false_of_execInvW' hB hI _ hNotNV2)
    (fun t addr k al ⟨hrt, hTIt⟩ hk hqk _ => by
      obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hrt hTIt addr acc
        hEl0 hNs hTy hPlain
      have hcfgU : Translate.cfgAt u addr = some c' := hFT.cfgAt_some_of_regs hSc'.cfg hrt.symm
      have hcfgX : Translate.cfgAt sX addr = some c' := (hI.1.1.2.2.2.2.1 addr).symm.trans hcfgU
      refine ⟨c', hSc', fun alt halt => ⟨?_, fun pa attrs ng gp hok => ?_⟩⟩
      · refine ⟨hrt, ?_⟩
        cases hu : alt.update with
        | none =>
          exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate, hu]) rfl hTIt
        | some upd =>
          exact takenInv_update_at' hTIt hcfgX halt hu rfl (by simp [hu])
      · obtain ⟨hmm, hlt, _⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hrt hTIt hSc'.cfg
          (hFetchFalse al) hk hqk alt halt pa attrs ng gp hok
        refine ⟨hmm, hlt, page_of_quantity' hk hqk halt hok, fun m' hdiff hdom => ⟨hrt, ?_⟩⟩
        have hMid : TakenInv sX { t with mem := Translate.applyUpdate c'.ee t.mem alt.update } := by
          cases hu : alt.update with
          | none =>
            exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate, hu]) rfl hTIt
          | some upd =>
            exact takenInv_update_at' hTIt hcfgX halt hu rfl (by simp [hu])
        obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hTIt hcfgX _).2 alt halt pa attrs ng gp hok
        exact takenInv_page' hB hMid hcfgX (hFetchFalse al) hWr h0 ho0 rfl hdiff hdom)
    (fun addr fault before ⟨hrb, hTIb⟩ hsh hdata =>
      excTakenDone_of_dataAbort' hW ha64 hI addr fault hrb hTIb hsh hdata)
    (fun addr before ⟨hrb, hTIb⟩ =>
      excTakenDone_of_alignmentAbort' hW ha64 hI addr acc hrb hTIb hLs hNotFetch)
  rcases hRes with ⟨t, hok, hrt, hTIt⟩ | ⟨tE, herr, hDone⟩
  · rw [hok]
    exact execInvW_of_sameRegs_takenInv' hI hrt hTIt
  · rw [herr]
    exact ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left (show IsExceptionTaken (.Error_ExceptionTaken ()) = true by rfl)]
         exact hDone⟩

end IsaWitness.Std.Cycle.Proof.S3V2Surge
