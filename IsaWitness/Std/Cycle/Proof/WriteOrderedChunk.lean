/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 1000000
public section

/-- Generalization of OrderedTerminal to include SIMD release stores. -/
private theorem orderedDataTranslated {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned : Bool) (value : BitVec (n * 8))
    (I : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (abort : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n (Sail.BitVec.castWidth value) t) := by
  unfold AArch64_MemSingle_set__1
  have sizeOk : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.assert (s := s) (P := fun _ t => t = s) sizeOk rfl)) fun _ t same => ?_
  subst t
  have lse : HaveLSE2Ext () s = .ok true s := by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, M.lse2]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨true, s, lse, rfl, rfl⟩ : Runs (HaveLSE2Ext ()) s (fun b t => b = true ∧ t = s))) fun _ t enabled => ?_
  obtain ⟨rfl, fixed⟩ := enabled
  subst t
  simp only [ite_true]
  have le : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  have allIn : AllInAlignedQuantity va n 16 s = .ok true s := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ s = .ok () s by rw [le]; rfl)]
    exact congrArg (fun b => EStateM.Result.ok b s) quantity
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨true, s, allIn, Runs.assert rfl rfl⟩ : Runs _ s (fun _ t => t = s))) fun _ t same => ?_
  subst t
  have mte : HaveMTE2Ext () s = .ok false s := by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, M.noMTE2]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨false, s, mte, Runs.pure ⟨rfl, rfl⟩⟩ :
      Runs (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked)) s (fun b t => b = false ∧ t = s)))
    fun _ t same => ?_
  obtain ⟨rfl, fixed⟩ := same
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (translateAddress I (data.elim Or.inl (fun h => Or.inr (Or.inr h))) aligned _))
    fun ad translated result => ?_
  obtain ⟨alt, member, events, agrees, walked, accesses⟩ := result
  obtain ⟨pa, attrs, ng, gp, outcome, ordinary, noWrap⟩ := allGood alt member
  rw [outcome] at agrees
  obtain ⟨_, status, actualPA, _, _⟩ := agrees
  have noFault : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  have dataBase : leafBase acc (translate c (memOf s) (accessOf acc aligned) va) s = s := by
    unfold leafBase
    split
    · exact regsAt_data (by rcases data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [dataBase] at walked
  have noTags : featureAt translated.regs .FEAT_MTE2 = false := walked.1 ▸ M.noMTE2
  have quiet : Register.SPESampleInFlight.get translated.regs = false := walked.1 ▸ I.noSPE
  simp only [noFault, Bool.false_eq_true, ite_false]
  have tme : HaveTME () translated = .ok (featureAt translated.regs .FEAT_TME) translated := by rw [HaveTME, feature_run]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, _, tme, rfl⟩ : Runs _ translated (fun _ u => u = translated))) fun _ t same => ?_
  subst t
  simp only [I.plain.1, Bool.false_eq_true, ite_false, pure_bind, ite_self]
  have query : (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked) : SailM Bool) translated = .ok false translated := by
    rw [bind_okS (show HaveMTE2Ext () translated = .ok false translated by rw [HaveMTE2Ext, feature_run, noTags])]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, _, query, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  have spe : readReg Register.SPESampleInFlight translated = .ok false translated :=
    congrArg (fun b => EStateM.Result.ok b translated) quiet
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, _, spe, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefPMRS) (fun _ _ f => f))) fun _ before statusDraw => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefBool) (fun _ _ f => f))) fun seed stage atomicDraw => ?_
  have regs := atomicDraw.1.trans (statusDraw.1.trans walked.1)
  refine normalOrTakenWith_bind (orderedAtomicChoice_with_terminal va ad acc aligned false seed stage ordered I.plain.2.2.2.1
    (fun t same => abort t (same.trans regs))) fun atomic chosen permit => ?_
  obtain ⟨rfl, atomicFrame⟩ := permit
  simp only [ite_true]
  have whole := walked.then_frame ((statusDraw.trans atomicDraw).trans atomicFrame)
  have npos : 0 < n := by omega
  have outside := ordinary 0 npos
  rw [Nat.add_zero, ← actualPA] at outside
  have address : ad.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat ∧
      ad.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat := by
    unfold isMMIO at outside
    simpa only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] using outside
  have gic : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)).toNat = GIC_BASE.toNat := by decide
  have uart : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)).toNat = UART_BASE.toNat := by decide
  have notGic := slice_ne ad.paddress.address _ (by rw [gic]; exact address.1)
  have notUart := slice_ne ad.paddress.address _ (by rw [uart]; exact address.2)
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (physMemWrite_run ad n acc _ chosen
    (by rw [notGic, Bool.and_false]) notUart)) fun ret final written => ?_
  obtain ⟨ok, mem, regs, choice, cycles, output, tg, evt, log, shape⟩ := written
  simp only [ok, Bool.false_eq_true, ite_false]
  have eventsEq : final.events.toList = s.events.toList ++ (events ++ [evt]) := by
    rw [log, Array.toList_push, whole.2.2.1, List.append_assoc]
  refine Or.inl ⟨(), final, rfl, alt, member, pa, attrs, ng, gp, outcome, regs.trans whole.1, ?_, ?_, ?_,
    choice.trans whole.2.2.2.1, cycles.trans whole.2.2.2.2.1, output.trans whole.2.2.2.2.2.1,
    tg.trans whole.2.2.2.2.2.2⟩
  · rw [mem, whole.2.1, actualPA]
  · left
    rw [eventsEq, ← Array.length_toList, List.drop_left, memAccesses_append, accesses, shape, actualPA]
  · rw [eventsEq, ← Array.length_toList, List.take_left]

theorem orderedDataChunk {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (memory : MemPremises s)
    (aligned : Bool) (value : BitVec (n * 8)) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    Runs (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n (Sail.BitVec.castWidth value) t) ∨
      ∃ t, AArch64_MemSingle_set__1 va n acc aligned false value s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rcases data with h | h <;> rw [h] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine orderedDataTranslated aligned value scope data memory width quantity ?_ ordered entry
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    exact ⟨pa, attrs, ng, gp, outcome,
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
  · exact .inr (memSingleSet_fault_taken_with_terminal terminal s va n acc aligned false value width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_with_terminal scope data aligned faults (entry s rfl)))

theorem orderedDataQuantity {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ v t, Mem_set__2 va n acc false false value s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  change NormalOrTakenWith terminal (Mem_set__2 va n acc false false value) s (fun _ t => t.regs = s.regs)
  let aligned := IsAligned__1 va n
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1646) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1647) FrameOk.undefBool) (fun _ _ f => f))) fun _ u second => ?_
  have initial := frame.trans second
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u initial)) fun _ before result => ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have prep := initial.trans checked
  have endian := ordBigEndianD_run scope (by rcases data with h | h <;> rw [h] <;> rfl) little prep.1
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨false, _, endian, rfl, rfl⟩ :
    Runs (BigEndian acc.acctype) before (fun v t => v = false ∧ t = LdstKit.bigEndState before))) fun _ t effect => ?_
  obtain ⟨rfl, fixed⟩ := effect
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let after := LdstKit.bigEndState before
  have ready := prep.trans (frame_bigEndState before)
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨true, after,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ after (fun v t => v = true ∧ t = after)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.assert (s := after) (P := fun _ t => t = after) sizeOK rfl)) fun _ t same => ?_
  subst t
  simp only [Sail.BitVec.castWidth_eq]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf after = memOf s := by unfold memOf; rw [ready.2.1]
  rcases orderedDataChunk currentScope data (orderedMemPremises scope memory ready.1)
    aligned value quantity width ordered (by rw [sameMem]; exact backing)
    (fun t same => entry t (same.trans ready.1)) with ⟨out, done, result, post⟩ | fault
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
    exact Or.inl ⟨out, done, result, same.trans ready.1⟩
  · exact Or.inr fault

end
end IsaWitness.Std.Translate.Proof
