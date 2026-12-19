/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedLoadRun
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.ModelIface.Step.Export.UserLoadSteps
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Retain the precise single-read subrun of the aligned eight-byte GPR path. -/
theorem alignedRead {s : State} {acc : AccessDescriptor} {c : Cfg}
    (I : InScope s 0#64 acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (gpr : acc.acctype = .AccessType_GPR)
    (chunk : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧
        pa + 8 ≤ 2 ^ 56 ∧ ∀ i < 8, ((applyUpdate c.ee s.mem alt.update).get?
          (pa + i)).isSome) :
    Runs (Mem_read__2 0#64 8 acc false false) s (fun _ t =>
      ∃ q u v, Frame s q ∧ AArch64_MemSingle_read__1 0#64 8 acc true false q = .ok v u ∧
        t.events = u.events) := by
  have al : IsAligned__1 0#64 (↑(8 : Nat) : Int) = true := rfl
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, al, Bool.not_true, Bool.false_and, Bool.and_false,
    show (8 == 16) = false from rfl, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label u f1 =>
    Runs.frameOk (FrameOk.undefConstraint label) fun _ u' f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label v f3 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun value q f4 => ?_))
  have fr := ((f1.trans f2).trans f3).trans f4
  have ready := inScope_same_regs_mem I fr.1 fr.2.1
  have M' : MemPremises q :=
    ⟨fr.1 ▸ M.lse2, fr.1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) fr.1).trans M.noAlignCheck⟩
  have hm : memOf q = memOf s := by unfold memOf; rw [fr.2.1]
  obtain ⟨v',u,run,post⟩ := readSingleChunk_run (n := 8) true false ready A M'
    (by decide) (by simp) (by unfold inQuantity16; decide)
    (by rw [hm,fr.2.1]; exact chunk) (fun _ => rfl)
  obtain ⟨_,_,_,_,_,_,_,regs,_⟩ := post
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, M'.lse2]) ?_)))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert (by decide) (Runs.pure ?_))
  simp only [show (Align_bits (BitVec.subInt (BitVec.addInt 0#64 (↑(8 : Nat) : Int)) 1) 16 ==
    Align_bits 0#64 16) = true from rfl, ↓reduceIte]
  refine runs_map ⟨v',u,run,?_⟩
  rw [gpr]
  have r := regs.trans fr.1
  refine Runs.bind ⟨_,_,LdstKit.bigEndian_run u (r ▸ I.execEL0) (r ▸ I.aarch64)
    (r ▸ I.noA32) (r ▸ I.aa64el0),?_⟩
  exact Runs.pure ⟨q,u,v',fr,run,(frame_bigEndState u).2.2.1⟩

end IsaWitness.ModelIface.Step.Export.UserLoadSteps
