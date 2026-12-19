/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicMappedRun

public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false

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

/-- CAS expects one and reads zero. The actual call leaves memory unchanged,
reads one byte at PA 0x20000 after the walk and commits no writes. -/
theorem cas_fail_sat :
    ∃ (s t : State) (acc : AccessDescriptor) (old : BitVec 8),
      s = start ∧ acc.modop = .MemAtomicOp_CAS ∧ 1#8 ≠ old ∧ old = 0#8 ∧
      (Mem.Call.atomic 0#64 1#8 2#8 acc).run s = .ok old t ∧ t.mem = s.mem ∧
      ∃ evs, t.events.toList = s.events.toList ++ evs ∧
        memAccesses evs = (translate config (memOf s) (accessOf acc true) 0#64).reads.map
          (fun a => (false, a, 8)) ++ [(false, 0x20000, 1)] ∧
        (memAccesses evs).filter Prod.fst = [] := by
  obtain ⟨s,t,acc,hs,hcas,run,mem,evs,pref,events⟩ := cas_mapped_run 1 2
  refine ⟨s,t,acc,0,hs,hcas,by decide,rfl,run,mem,evs,pref,events,?_⟩
  rw [events, List.filter_append]
  have empty (xs : List Nat) :
      (xs.map (fun a => (false, a, (8 : Nat)))).filter Prod.fst = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  rw [empty]
  rfl

end IsaWitness.Release.Instruction.Atomic
end
