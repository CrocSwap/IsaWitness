/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreOrd

@[expose] public noncomputable section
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

/-! # `Mem_set__2` for any data store descriptor (`DataStoreAcc`: plain or acquire/release) -/

namespace IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Mem
open IsaWitness.Std.Translate.Proof

theorem storeAcc_of_data {acc : AccessDescriptor} (A : DataStoreAcc acc)
    (h : (acc.acqsc || acc.acqpc || acc.relsc) = false) : StoreAcc acc :=
  A.toPlain h

/-- **The store theorem for `DataStoreAcc`** (`MemSet2Plan` with its ordered-aligned premise): plain
stores by
`memSet2_plan`, acquire/release stores (aligned, single) by `storeOrdAligned`. Not covered (`hres`,
`hord`):
the SIMD 16-byte cases of `memSet2_plan`, ordered pairs, and ordered SIMD 16-byte 8-aligned stores.
-/
theorem memSet2_planD (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (ispair hi :
    Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : DataStoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : ispair = true → (n = 8 ∨ n = 16) ∧ hi =
        false)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan) (hok : PlanOk s va acc n plan)
    (hal : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hres : acc.acctype = AccessType.AccessType_ASIMD → n = 16 → va.toNat % 8 = 0 →
      ispair = false ∧ va.toNat % 16 = 0)
    (hord : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      ispair = false ∧ (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
          = false) :
    ∃ s', Mem_set__2 va n acc ispair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  cases ho : (acc.acqsc || acc.acqpc || acc.relsc)
  · exact memSet2_plan s va acc n ispair hi v c plan I (storeAcc_of_data A ho) M hn hp hsame hplan
      hok hle hres
  · obtain ⟨rfl, hv⟩ := hord ho
    have ha := hal ho
    obtain ⟨hmmio, hwrapP, hdesc⟩ := hok
    exact storeOrdAligned s va acc n hi v c plan I A M hn ha (inQuantity16_of_aligned hn ha) hplan
        hmmio hwrapP
      hdesc hle hv


/-- The generic data-store chunk theorem for both alignment and pair flags. -/
theorem singleStore_holds : SingleStore := by
  intro s va acc aligned pair n v c I A M size pairSize quantity chunks ordered
  obtain ⟨u, t, hrun, alt, member, pa, attrs, g, p, outcome, regs, mem, choice, cycles, output, -⟩
      :=
    storeSingleData_run aligned pair v I A M.lse2 M.noMTE2 size pairSize quantity ordered chunks
  rw [castWidth_eq_cast (Nat.mul_comm n 8)] at mem
  exact ⟨u, t, hrun, alt, member, pa, attrs, g, p, outcome, regs, mem, choice, cycles, output⟩

/-- The complete store plan, including ordered pairs and ordered ASIMD halves. -/
theorem memSet2_plan_holds : MemSet2Plan := by
  intro s va acc n pair hi v c plan I A M hn hp hsame hplan hok hle haligned
  cases ho : (acc.acqsc || acc.acqpc || acc.relsc)
  · exact memSet2_plan_plain s va acc n pair hi v c plan I (A.toPlain ho) M hn hp hsame hplan hok
      hle
  · obtain ⟨hmmio, hwrapP, hdesc⟩ := hok
    by_cases hvec : acc.acctype = AccessType.AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0
    · obtain ⟨hasimd, hn16, h8⟩ := hvec
      have hal2 : isAligned va (n / 2) = true := by simpa [isAligned, hn16] using h8
      exact storeVec_halvesData s va acc n pair hi v c plan I A M (by omega) hal2 hasimd hn16
        hsame hplan hmmio hwrapP hdesc (fun _ => haligned ho) hle
    · have hal := haligned ho
      exact storeDataAligned s va acc n pair hi v c plan I A M hn hal (inQuantity16_of_aligned hn
          hal)
        hplan hmmio hwrapP hdesc (fun h => ⟨(hp h).1, ho⟩) hle (hv_of_data A.data hvec)


end IsaWitness.Std.Mem.Store
