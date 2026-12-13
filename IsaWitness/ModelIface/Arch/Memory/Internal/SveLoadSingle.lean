/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.DataLoadAccV2
public import IsaWitness.ModelIface.Arch.Fetch.SveFetchTransport
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle
import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem readSingleChunk_runV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (aligned pair : Bool) (I : InScopeV2 s va acc c) (A : DataLoadAccV2 acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pairSize : pair = true → n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    Runs (AArch64_MemSingle_read__1 va n acc aligned pair) s
      (fun value t => ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value t)
          := by
  unfold AArch64_MemSingle_read__1
  refine Runs.bind (Runs.assert (by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f1 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun initial v f2 => ?_))
  have entry := f1.trans f2
  have J := inScope_same_regs_memV2 I entry.1 entry.2.1
  have hmem : memOf v = memOf s := by unfold memOf; rw [entry.2.1]
  have lse : featureAt v.regs .FEAT_LSE2 = true := entry.1 ▸ M.lse2
  have mte : featureAt v.regs .FEAT_MTE2 = false := entry.1 ▸ M.noMTE2
  refine Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, lse]) ?_)
  have le : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert le (Runs.pure (Runs.assert quantity ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mte]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ((translateAddressV2 J (DataKind.translateKind A.data) aligned _).mono
    fun ad translated proof => ?_)
  obtain ⟨alt, member, events, agrees, walk, _⟩ := proof
  simp only [hmem] at member
  obtain ⟨pa, attrs, ng, gp, success, regular, noWrap, present⟩ := allGood alt member
  rw [success] at agrees
  obtain ⟨actualVA, status, actualPA, _, _⟩ := agrees
  have noFault : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  have dataBase : leafBase acc (translate c (memOf v) (accessOf acc aligned) va) v = v := by
    unfold leafBase
    split
    · exact regsAt_data (by rcases A.data with h | h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [dataBase] at walk
  have walkS : FrameUpd c.ee s translated events alt.update := by
    simpa only [List.nil_append] using entry.ev.then_upd walk
  have noTags : featureAt translated.regs .FEAT_MTE2 = false := walkS.1 ▸ M.noMTE2
  have quiet : Register.SPESampleInFlight.get translated.regs = false := walkS.1 ▸ I.noSPE
  simp only [noFault, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [I.plain.1, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, noTags]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (v := false)
    (show readReg Register.SPESampleInFlight translated = .ok false translated from
      congrArg (fun b => EStateM.Result.ok b translated) quiet) ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f3 =>
    Runs.frameOk (FrameOk.undefBool label) fun seed stage f4 => ?_))
  refine Runs.bind ((transferAtomic_run va ad acc aligned pair seed stage A.plain.1 A.plain.2.1
      ordered).mono
    fun atomic m hm => ?_)
  subst m
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f5 =>
    Runs.frameOk (FrameOk.undefPMRS label) fun initStatus ready f6 => ?_))
  have readyFrame := ((f3.trans f4).trans f5).trans f6
  have whole := walkS.then_frame readyFrame
  have actualRegular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false := by
    rw [actualPA]
    exact regular
  have actualPresent : ∀ i < n, ∃ b, ready.mem.get? (ad.paddress.address.toNat + i) = some b := by
    rw [whole.2.1, actualPA]
    intro i hi
    exact Option.isSome_iff_exists.mp (present i hi)
  have bound : 0 < n := by omega
  have transfer := transferRead_run (s := ready) (ad := ad) (acc := acc) aligned pair atomic
      initStatus initial
    bound pairSize (actualPA ▸ noWrap) actualRegular actualPresent
  have endResult : Runs (transferRead ad n acc aligned pair atomic initStatus initial) ready
      (fun value t => ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value t)
          :=
    transfer.mono (fun result final post => ?_)
  · change Runs (readSinglePhysical ad n acc aligned pair atomic initStatus initial) ready _
    rw [transferRead_eq _ _ _ _ _ _ _ _ bound pairSize]
    exact endResult
  obtain ⟨frame, bytes⟩ := post
  refine ⟨alt, member, pa, attrs, ng, gp, success, frame.regs.trans whole.1, frame.mem.trans
      whole.2.1,
    ?_, frame.choice.trans whole.2.2.2.1, frame.cycles.trans whole.2.2.2.2.1,
    frame.output.trans whole.2.2.2.2.2.1, frame.tags.trans whole.2.2.2.2.2.2⟩
  simpa only [whole.2.1, actualPA] using bytes

end IsaWitness.Std.Mem.Store
end
