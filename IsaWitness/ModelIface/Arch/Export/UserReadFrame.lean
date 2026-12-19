/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
import IsaWitness.ModelIface.Arch.Memory.Internal.UserReadPlanFrame
import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg

public section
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

theorem readFrameOfPlan {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} {v : BitVec (n * 8)} {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : DataLoadAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pairSize : pair = true → n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : readPlan s va n = some plan) (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (backed : ∀ i < n, ((planUpd C.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true)
    (hlow : va.getLsbD 55 = false)
    (hdis : ∀ (q y : BitVec 64) (c : Cfg) (pa : Nat), cfgAt s y = some c →
      el0ReadPA? s q = some pa →
      ∀ a ∈ (translate c (memOf s) ⟨false, true, false, true⟩ y).reads, ∀ i < 8, pa ≠ a + i)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t)) :
    (∀ i < n, v.extractLsb' (8 * i) 8 = ArchExport.Mem.Store.planByte C.ee plan s.mem i) ∧
    (∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x) := by
  obtain ⟨v', t', hP, hR', -, -, config, bytes, mem, -⟩ :=
    Mem.Store.readCallPlan_holds s va acc n pair C plan I A M size pairSize scope planEq planOk
        backed little ordered
  have heq : v = v' ∧ t = t' := by
    rcases hrun with h | ⟨hp, h⟩
    · have := h.symm.trans hP
      cases this
      exact ⟨rfl, rfl⟩
    · have := h.symm.trans (hR' hp)
      cases this
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := heq
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  refine ⟨bytes, fun x hx => ?_⟩
  have hxC : cfgAt s x = some C := by
    rw [UserView.cfgAt_sameVARange s x va (by rw [hx, hlow])]
    exact I.cfg
  exact readPlanFrame planEq hcfg (config x) hxC mem hdis

end IsaWitness.Std.Mem.Store
