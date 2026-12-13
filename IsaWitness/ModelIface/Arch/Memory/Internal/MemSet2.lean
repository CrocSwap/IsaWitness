/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreVec
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePairU
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt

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

/-! # `Mem_set__2` over every branch (the store half of the generic memory theorem) -/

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

theorem hv_of_data {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (h : ¬ (acc.acctype = AccessType.AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0)) :
    (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
  rcases data with hg | ha
  · rw [hg]; rfl
  · cases h8 : isAligned va 8
    · have := isAligned1_false va 8 (by decide) h8
      first
        | (rw [this, Bool.and_false])
        | (simp only [Int.natCast_ofNat] at this; rw [this, Bool.and_false])
        | (simp at this; simp [this])
    · have h8' : va.toNat % 8 = 0 := by unfold isAligned at h8; simpa using h8
      have hn : n ≠ 16 := fun hn => h ⟨ha, hn, h8'⟩
      rw [ha]; simp [hn]

theorem hv_of {acc : AccessDescriptor} {va : BitVec 64} {n : Nat} (A : StoreAcc acc)
    (h : ¬ (acc.acctype = AccessType.AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0)) :
    (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false :=
  hv_of_data A.gpr h

/-- **The store theorem** over every `Mem_set__2` branch: aligned single, LSE2 single, per-byte,
pair halves,
SIMD 16-byte halves (16-aligned). GPR or SIMD&FP data, plain (`StoreAcc`). Not covered (`hres`):
SIMD 16-byte
stores that are 8- but not 16-aligned, and SIMD 16-byte pairs that are 8-aligned. -/
theorem memSet2_plan (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (ispair hi :
    Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : ispair = true → (n = 8 ∨ n = 16) ∧ hi =
        false)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan) (hok : PlanOk s va acc n plan)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hres : acc.acctype = AccessType.AccessType_ASIMD → n = 16 → va.toNat % 8 = 0 →
      ispair = false ∧ va.toNat % 16 = 0) :
    ∃ s', Mem_set__2 va n acc ispair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  obtain ⟨hmmio, hwrapP, hdesc⟩ := hok
  by_cases hvc : acc.acctype = AccessType.AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0
  · obtain ⟨hvec, h16, h8⟩ := hvc
    obtain ⟨hip, h16a⟩ := hres hvec h16 h8
    subst hip
    have hal2 : isAligned va (n / 2) = true := by unfold isAligned; subst h16; simpa using h8
    exact storeVec_halves s va acc n hi v c plan I A M (by omega) hal2 hvec h16 h16a hsame hplan
        hmmio hwrapP
      hdesc hle
  have hv := hv_of (va := va) (n := n) A hvc
  cases ispair
  · by_cases hal : isAligned va n = true
    · exact storeGPRAligned_holds s va acc n hi v c plan I A M hn hal (inQuantity16_of_aligned hn
        hal) hplan
        hmmio hwrapP hdesc hle hv
    · have hal' : isAligned va n = false := by simpa using hal
      by_cases hq : inQuantity16 va n
      · exact storeGPRUnalignedQ_holds s va acc n hi v c plan I A M hn hal' hq hplan hmmio hwrapP
          hdesc hle hv
      · exact storeGPRCross_holds s va acc n hi v c plan I A M hn hq hsame hplan hmmio hwrapP hdesc
          hle hv
  · obtain ⟨hn8, rfl⟩ := hp rfl
    by_cases hal2 : isAligned va (n / 2) = true
    · exact storeGPR_pair s va acc n v c plan I A M hn8 hal2 hsame hplan hmmio hwrapP hdesc hle
    · have hal2' : isAligned va (n / 2) = false := by simpa using hal2
      by_cases hq : inQuantity16 va n
      · exact storeGPR_pairUQ s va acc n false v c plan I A M hn8 hal2' hq hplan hmmio hwrapP hdesc
          hle
      · exact storeGPR_pairUX s va acc n v c plan I A M hn8 hal2' hq hsame hplan hmmio hwrapP hdesc
          hle


/-- The complete plain-store plan, including every pair and alignment case of the ASIMD halves
  branch. -/
theorem memSet2_plan_plain (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (ispair
    hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : ispair = true → (n = 8 ∨ n = 16) ∧ hi =
        false)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan) (hok : PlanOk s va acc n plan)
    (hle : runVal (BigEndian acc.acctype) s = some false) :
    ∃ s', Mem_set__2 va n acc ispair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  by_cases hvec : acc.acctype = AccessType.AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0
  · obtain ⟨hasimd, hn16, h8⟩ := hvec
    obtain ⟨hmmio, hwrap, hdesc⟩ := hok
    have hal2 : isAligned va (n / 2) = true := by simpa [isAligned, hn16] using h8
    exact storeVec_halvesPlain s va acc n ispair hi v c plan I A M (by omega) hal2 hasimd hn16
      hsame hplan hmmio hwrap hdesc hle
  · exact memSet2_plan s va acc n ispair hi v c plan I A M hn hp hsame hplan hok hle
      (fun ha hn h8 => (hvec ⟨ha, hn, h8⟩).elim)


end IsaWitness.Std.Mem.Store
