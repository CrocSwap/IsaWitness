/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Memory.Internal.StorePlanDistinct
import IsaWitness.ModelIface.Arch.Memory.Internal.StorePairXRegs
public import IsaWitness.ModelIface.Arch.Interface.Defs.UserStorePlan
import IsaWitness.ModelIface.Arch.Memory.Internal.StorePairQRegs
import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreReadback
public import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg

@[expose] public noncomputable section
/-! Pair stores aligned to a single register, including stores spanning two 16-byte quantities. -/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Std.Mem.Store
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]

theorem writePCallPlanHalf {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : ArchExport.Mem.Store.DataStoreAcc acc) (M : MemPremises s)
    (size : n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hal2 : isAligned va (n / 2) = true) (w : BitVec (n * 8)) :
    ∃ t : State, (Mem.Call.writeP va n acc true w).run s = .ok () t ∧ t.regs = s.regs := by
  obtain ⟨hmmio, hwrapP, hdesc⟩ := planOk
  have hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := by rw [hgpr]; rfl
  by_cases hq : inQuantity16 va n
  · obtain ⟨t, hok, hregs, -, -⟩ := storePairQ_regs s va acc n false w C plan I
      (storeAcc_of_data ⟨A.data, A.write, A.read, A.plain⟩ hplain) M size hal2 hq planEq hmmio
      hwrapP hdesc little hv
    exact ⟨t, by simpa only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] using hok, hregs⟩
  obtain ⟨t, hok, hregs⟩ := storePairX_regs s va acc n w C plan I
    (storeAcc_of_data ⟨A.data, A.write, A.read, A.plain⟩ hplain) M size hal2 hq scope planEq hmmio
    hwrapP hdesc little hv
  exact ⟨t, by simpa only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] using hok, hregs⟩

theorem writePCallViewHalf {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : ArchExport.Mem.Store.DataStoreAcc acc) (M : MemPremises s)
    (size : n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hal2 : isAligned va (n / 2) = true)
    (hlow : va.getLsbD 55 = false)
    (away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i)
    (w : BitVec (n * 8)) :
    ∃ t : State, (Mem.Call.writeP va n acc true w).run s = .ok () t ∧ t.regs = s.regs ∧
      (∀ j < n, el0ReadPA? s (va + BitVec.ofNat 64 j) = some plan[j]!.1 →
        el0ReadByte? t (va + BitVec.ofNat 64 j) = some (w.extractLsb' (8 * j) 8)) ∧
      (∀ x : BitVec 64, x.getLsbD 55 = false →
        (∀ pa, el0ReadPA? s x = some pa →
          (∀ p ∈ plan, p.1 ≠ pa) ∧ ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, pa ≠ u.addr + i) →
        el0ReadByte? t x = el0ReadByte? s x) := by
  obtain ⟨t, hr, hregs⟩ := writePCallPlanHalf I A M size scope planEq planOk little
      hgpr hplain hal2 w
  have uniq := storePlan_distinct planEq (by omega)
  obtain ⟨hmmio, hwrapP, hdesc⟩ := planOk
  have hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := by rw [hgpr]; rfl
  obtain ⟨u, hok, -, -, -, hmem, -⟩ := storeGPR_pair s va acc n w C plan I
    (storeAcc_of_data ⟨A.data, A.write, A.read, A.plain⟩ hplain) M size hal2 scope planEq hmmio
    hwrapP hdesc little hv
  simp only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] at hr
  rw [hok] at hr
  cases hr
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  refine ⟨t, ?_, hregs, fun j hj hpa => ?_, fun x hx data => ?_⟩
  · simpa only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] using hok
  · have h := storeFold_readback (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
      planEq hcfg hregs hmem hmmio uniq away hj hpa
    rw [h]
    congr 1
  · have hxC : cfgAt s x = some C := by
      rw [UserView.cfgAt_sameVARange s x va (by rw [hx, hlow])]
      exact I.cfg
    exact (storeFold_locality (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
      planEq hcfg (IsaWitness.Std.Translate.Proof.cfgAt_regs_only s t x hregs) hxC hmem
      (fun a ha i hi p hp => away p hp x C readAccess hxC a ha i hi) data).1

end IsaWitness.Std.Mem.Store
