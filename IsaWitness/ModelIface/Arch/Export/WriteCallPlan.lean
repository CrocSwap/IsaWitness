/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Interface.Defs.UserStorePlan
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreAlignedRegs
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreCross
import IsaWitness.ModelIface.Arch.Memory.Internal.StorePlanDistinct
import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreReadback
public import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg

@[expose] public noncomputable section
/-! (card-kit lane L3, Doug D1999; reviewer-3 W2) A plain scalar GPR store call with the
fields of `WriteReady` succeeds, keeps every register, and writes the plan's bytes (with the plan's
descriptor updates). -/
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

/-- **The aligned store call** (`Mem.Call.write`, non-pair): with `WriteReady`'s fields,
with a GPR plain
(non-ordered) access and `va` aligned to `n`, the call succeeds, keeps every register, and memory is
the plan fold (the bytes of `w`, little-endian, after each entry's descriptor update). -/
theorem writeCallPlan {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : ArchExport.Mem.Store.DataStoreAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false) (hal : isAligned va n = true)
    (w : BitVec (n * 8)) :
    ∃ t : State, (Mem.Call.write va n acc w).run s = .ok () t ∧ t.regs = s.regs ∧
      t.mem = plan.zipIdx.foldl (fun m (p, i) =>
        (applyUpdate C.ee m p.2).insert p.1
          ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) s.mem := by
  obtain ⟨hmmio, hwrapP, hdesc⟩ := planOk
  have hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := by rw [hgpr]; rfl
  obtain ⟨t, hok, hregs, hmem, -⟩ := storeAligned_regs s va acc n false w C plan I
    (storeAcc_of_data ⟨A.data, A.write, A.read, A.plain⟩ hplain) M size hal
    (inQuantity16_of_aligned size hal) planEq hmmio hwrapP hdesc little hv
  refine ⟨t, ?_, hregs, hmem⟩
  simpa only [Mem.Call.run, Mem_set, Sail.BitVec.castWidth_eq] using hok

/-- A plain scalar store at any alignment keeps every register and writes the plan fold.
The byte path uses the scope of each address, so consecutive virtual pages may map to
nonconsecutive physical pages. -/
theorem writeCallPlanAnyAlign {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : ArchExport.Mem.Store.DataStoreAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (w : BitVec (n * 8)) :
    ∃ t : State, (Mem.Call.write va n acc w).run s = .ok () t ∧ t.regs = s.regs ∧
      t.mem = plan.zipIdx.foldl (fun m (p, i) =>
        (applyUpdate C.ee m p.2).insert p.1
          ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) s.mem := by
  classical
  by_cases hal : isAligned va n = true
  · exact writeCallPlan I A M size planEq planOk little hgpr hplain hal w
  obtain ⟨hmmio, hwrapP, hdesc⟩ := planOk
  have hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := by rw [hgpr]; rfl
  have accOk := storeAcc_of_data (acc := acc) ⟨A.data, A.write, A.read, A.plain⟩ hplain
  obtain ⟨t, hok, hregs, hmem, -⟩ :=
    if hq : inQuantity16 va n then
      storeUnalignedQ_regs s va acc n false w C plan I accOk M size (by simpa using hal) hq
        planEq hmmio hwrapP hdesc little hv
    else
      storeCross_regs s va acc n false w C plan I accOk M size hq scope
        planEq hmmio hwrapP hdesc little hv
  refine ⟨t, ?_, hregs, hmem⟩
  simpa only [Mem.Call.run, Mem_set, Sail.BitVec.castWidth_eq] using hok

private theorem writeCallViewOfPlan {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (hlow : va.getLsbD 55 = false)
    (away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i)
    (w : BitVec (n * 8))
    (run : ∃ t : State, (Mem.Call.write va n acc w).run s = .ok () t ∧ t.regs = s.regs ∧
        t.mem = plan.zipIdx.foldl (fun m (p, i) =>
          (applyUpdate C.ee m p.2).insert p.1
            ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) s.mem) :
    ∃ t : State, (Mem.Call.write va n acc w).run s = .ok () t ∧ t.regs = s.regs ∧
      (∀ j < n, el0ReadPA? s (va + BitVec.ofNat 64 j) = some plan[j]!.1 →
        el0ReadByte? t (va + BitVec.ofNat 64 j) = some (w.extractLsb' (8 * j) 8)) ∧
      (∀ x : BitVec 64, x.getLsbD 55 = false →
        (∀ pa, el0ReadPA? s x = some pa →
          (∀ p ∈ plan, p.1 ≠ pa) ∧ ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, pa ≠ u.addr + i) →
        el0ReadByte? t x = el0ReadByte? s x) := by
  obtain ⟨t, hr, hregs, hmem⟩ := run
  have uniq := storePlan_distinct planEq (by omega)
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  refine ⟨t, hr, hregs, fun j hj hpa => ?_, fun x hx data => ?_⟩
  · have h := storeFold_readback (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
      planEq hcfg hregs hmem planOk.1 uniq away hj hpa
    rw [h]
    congr 1
  · have hxC : cfgAt s x = some C := by
      rw [UserView.cfgAt_sameVARange s x va (by rw [hx, hlow])]
      exact I.cfg
    exact (storeFold_locality (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
      planEq hcfg (IsaWitness.Std.Translate.Proof.cfgAt_regs_only s t x hregs) hxC hmem
      (fun a ha i hi p hp => away p hp x C readAccess hxC a ha i hi) data).1

/-- EL0 readback and locality for a plain scalar store at any alignment. Each footprint
byte reads back at its matching read PA. Low addresses outside the written physical bytes
and descriptor updates retain their previous read result. -/
theorem writeCallViewAnyAlign {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : ArchExport.Mem.Store.DataStoreAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hlow : va.getLsbD 55 = false)
    (away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i)
    (w : BitVec (n * 8)) :
    ∃ t : State, (Mem.Call.write va n acc w).run s = .ok () t ∧ t.regs = s.regs ∧
      (∀ j < n, el0ReadPA? s (va + BitVec.ofNat 64 j) = some plan[j]!.1 →
        el0ReadByte? t (va + BitVec.ofNat 64 j) = some (w.extractLsb' (8 * j) 8)) ∧
      (∀ x : BitVec 64, x.getLsbD 55 = false →
        (∀ pa, el0ReadPA? s x = some pa →
          (∀ p ∈ plan, p.1 ≠ pa) ∧ ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, pa ≠ u.addr + i) →
        el0ReadByte? t x = el0ReadByte? s x) := by
  exact writeCallViewOfPlan I size scope planEq planOk hlow away w
    (writeCallPlanAnyAlign I A M size scope planEq planOk little hgpr hplain w)

/-- **What a low EL0 read sees after the aligned store call.** Same hypotheses as `writeCallPlan`
(naturally aligned, GPR, non-ordered stores only) plus scope over the footprint, a low `va`, and
`away`: no plan PA lies in a descriptor any walk from `s` reads. Then the call succeeds, keeps
every register, footprint byte `j` reads byte `j` of `w` (little-endian), and every low VA whose
PA is no plan PA and is outside the plan's leaf updates reads as before. -/
theorem writeCallView {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : ArchExport.Mem.Store.DataStoreAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false) (hal : isAligned va n = true)
    (hlow : va.getLsbD 55 = false)
    (away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i)
    (w : BitVec (n * 8)) :
    ∃ t : State, (Mem.Call.write va n acc w).run s = .ok () t ∧ t.regs = s.regs ∧
      (∀ j < n, el0ReadPA? s (va + BitVec.ofNat 64 j) = some plan[j]!.1 →
        el0ReadByte? t (va + BitVec.ofNat 64 j) = some (w.extractLsb' (8 * j) 8)) ∧
      (∀ x : BitVec 64, x.getLsbD 55 = false →
        (∀ pa, el0ReadPA? s x = some pa →
          (∀ p ∈ plan, p.1 ≠ pa) ∧ ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, pa ≠ u.addr + i) →
        el0ReadByte? t x = el0ReadByte? s x) := by
  exact writeCallViewOfPlan I size scope planEq planOk hlow away w
    (writeCallPlan I A M size planEq planOk little hgpr hplain hal w)

end IsaWitness.Std.Mem.Store
