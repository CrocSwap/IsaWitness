/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope
public import IsaWitness.Release.Instruction.Atomic.AtomicMappedRunDefs
public import IsaWitness.ModelIface.Arch.Export.UserAtomicPlan
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped IsaWitness.Std.Mem.Store.Atomic
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem mappedCasScope : InScope start 0#64 mappedCas config where
  cfg := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.cfg
  el0 := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.el0
  nonsecure := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.nonsecure
  kind := .inl rfl
  plain := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.plain
  s1on := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.s1on
  execEL0 := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.execEL0
  aarch64 := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.aarch64
  aa64el0 := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.aa64el0
  noA32 := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.noA32
  curSS := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.curSS
  noSPE := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.noSPE
  debugQuiet := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.debugQuiet
  descMem := by
    intro a ha
    rw [IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore.start_mem] at ha
    have same : (translate config (fun x => (lookup x).getD 0) (accessOf mappedCas true) 0#64).reads
      =
        (translate config (fun x => (lookup x).getD 0) (accessOf storeAcc true) 0#64).reads :=
      by decide +kernel
    rw [same, ← IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore.start_mem] at ha
    exact IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.descMem a ha

theorem mappedCasLeaf {alt : Alt}
    (ha : alt ∈ (translate config (memOf start) (accessOf mappedCas true) 0#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20000 a g p) ∧ alt.update = none := by
  rw [IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore.start_mem] at ha
  have chk : (translate config (fun x => (lookup x).getD 0) (accessOf mappedCas true) 0#64).alts.all
      okAt = true := by decide +kernel
  have ok := List.all_eq_true.mp chk alt ha
  unfold okAt at ok
  split at ok
  · rename_i pa a g p e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨⟨a, g, p, by rw [e, ok.1]⟩, ok.2⟩
  · cases ok

theorem mapped_chunks : ∀ alt ∈
    (translate config (memOf start) (accessOf mappedCas true) 0#64).alts,
    ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
      DataChunk (applyUpdate config.ee start.mem alt.update) pa 1 := by
  intro alt ha
  obtain ⟨⟨a,g,p,ok⟩, hu⟩ := mappedCasLeaf ha
  refine ⟨_, _, _, _, ok, by decide +kernel, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [hu, applyUpdate, IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore.start_get]
  exact ⟨0, by decide +kernel⟩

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

/-- Both byte CAS branches on the mapped GB10 page. Only a matching compare writes. -/
theorem cas_mapped_run (cmp val : BitVec 8) :
    ∃ (s t : State) (acc : AccessDescriptor), s = start ∧ acc.modop = .MemAtomicOp_CAS ∧
      (Mem.Call.atomic 0#64 cmp val acc).run s = .ok 0#8 t ∧
      t.mem = (if cmp = 0 then Mem.Store.storeBytes (n := 1) s.mem 0x20000 val else s.mem) ∧
      ∃ evs, t.events.toList = s.events.toList ++ evs ∧
        memAccesses evs = (translate config (memOf s) (accessOf acc true) 0#64).reads.map
          (fun a => (false, a, 8)) ++
          ((false, 0x20000, 1) :: if cmp = 0 then [(true, 0x20000, 1)] else []) := by
  have atom : AtomicAcc mappedCas := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,t,hr,alt,ha,pa,a,g,p,ok,vals,hm,_,_,_,_,evs,pref,ev⟩ :=
    IsaWitness.ModelIface.Arch.Export.UserAtomicPlan.atomic_effects (n := 1) cmp val
      mappedCasScope atom IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.memory.noMTE2 (by decide +kernel)
      (by decide +kernel) (.inl rfl) (by decide +kernel) mapped_chunks
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := mappedCasLeaf ha
  rw [ho] at ok
  cases ok
  have h := vals 0 (by decide)
  rw [hu, applyUpdate, IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore.start_get, show lookup (0x20000 + 0) = some 0 by decide +kernel] at h
  have hv : v = 0#8 := by simpa using (Option.some.inj h).symm
  subst v
  rw [hu] at hm ev
  refine ⟨start,t,mappedCas,rfl,rfl,hr,?_,evs,pref,?_⟩
  · simpa [result, mappedCas, applyUpdate, bne_iff_ne, ite_not] using hm
  · simpa [result, mappedCas, accessesOf, bne_iff_ne, ite_not] using ev

end IsaWitness.Release.Instruction.Atomic
