/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.SveLoadSingle
public import IsaWitness.ModelIface.Arch.Fetch.SveFetchTransport
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadRead2
import IsaWitness.ModelIface.Arch.Memory.Internal.LoadRead2
import IsaWitness.ModelIface.Arch.Memory.Defs.LoadRead2

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem loadAlignment_runV2 {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} (aligned : Bool) (I : InScopeV2 s va acc c) (A : DataLoadAccV2 acc)
    (M : MemPremises s) (sameRegs : t.regs = s.regs)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    Runs (if !aligned then AArch64_UnalignedAccessFaults acc va n else pure false) t
      (fun b u => b = false ∧ Frame t u) := by
  cases ha : aligned
  · have noOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      cases h : (acc.acqsc || acc.acqpc || acc.relsc)
      · rfl
      · have := ordered h
        simp only [ha, Bool.false_eq_true] at this
    simp only [Bool.not_false, ↓reduceIte]
    unfold AArch64_UnalignedAccessFaults
    refine Runs.bind (runs_of_runVal (alignmentEnforced_det s I.execEL0) M.noAlignCheck sameRegs
      fun after frame => ?_)
    have hg : (acc.acctype == AccessType.AccessType_GCS) = false := by
      rcases A.data with kind | kind | kind <;> rw [kind] <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hg, A.plain.1, A.plain.2.1, A.plain.2.2,
      noOrdered, I.plain.2.2.2.1, Bool.or_false]
    exact Runs.pure ⟨rfl, frame⟩
  · exact Runs.pure ⟨rfl, .refl _⟩

private theorem beforeRead2_runV2 {α : Type} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} {next : BitVec (n * 8) → SailM α} {P : α → State → Prop}
    (aligned : Bool) (I : InScopeV2 s va acc c) (A : DataLoadAccV2 acc) (M : MemPremises s)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (continuation : ∀ value t, Frame s t → Runs (next value) t P) :
    Runs (beforeRead2 va n acc aligned next) s P := by
  unfold beforeRead2
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label u f1 =>
    Runs.frameOk (FrameOk.undefConstraint label) fun _ u' f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label v f3 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun value v' f4 => ?_))
  have initial := ((f1.trans f2).trans f3).trans f4
  refine Runs.bind ((loadAlignment_runV2 aligned I A M initial.1 ordered).mono
    fun fault after ⟨noFault, frame⟩ => ?_)
  simp only [noFault, Bool.false_eq_true, ↓reduceIte]
  exact continuation value after (initial.trans frame)

theorem memRead2_quantitySingle_runV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
    Cfg}
    {n : Nat} (hi : Bool) (I : InScopeV2 s va acc c) (A : DataLoadAccV2 acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (q : inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (n : Int) = true)
    (chunk : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int))) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) :
    Runs (Mem_read__2 va n acc false hi) s
      (fun value t => ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int)))
                        va) c.ee n value t) := by
  have notNV : (acc.acctype == .AccessType_NV2) = false := by
    rcases A.data with kind | kind | kind <;> rw [kind] <;> rfl
  have pre : LdstKit.BigEnd.bigEndPre s.regs := ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
  have le : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    rw [LdstKit.BigEnd.bigEndian_run' _ notNV s pre] at little
    exact Option.some.inj little
  let aligned := IsAligned__1 va (n : Int)
  unfold Mem_read__2
  refine beforeRead2_runV2 aligned I A M ordered fun _ t frame => ?_
  have ready := inScope_same_regs_memV2 I frame.1 frame.2.1
  have hmem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
  have M' : MemPremises t :=
    ⟨frame.1 ▸ M.lse2, frame.1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) frame.1).trans M.noAlignCheck⟩
  have tChunk : ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          ∧
        ∀ i < n, ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome := by
    rw [hmem, frame.2.1]
    exact chunk
  simp only [noHalves, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, M'.lse2]) ?_)))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  have leSize : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.assert leSize (Runs.pure ?_))
  rw [show (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = true
      from q]
  simp only [↓reduceIte]
  refine runs_map ((readSingleChunk_runV2 aligned false ready A M' size
    (fun h => False.elim (Bool.false_ne_true h)) q tChunk ordered).mono fun value endState read =>
        ?_)
  rw [hmem] at read
  have readOriginal := ReadPost.before frame read
  have regs : endState.regs = s.regs := by
    obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := readOriginal
    exact regs
  refine Runs.bind ⟨_, _, LdstKit.BigEnd.bigEndian_run' _ notNV endState (regs ▸ pre), ?_⟩
  simp only [regs, le, Bool.false_eq_true, ↓reduceIte]
  exact Runs.pure (ReadPost.cast (ReadPost.cast (ReadPost.after readOriginal (frame_bigEndState
      endState))))

end IsaWitness.Std.Mem.Store
end
