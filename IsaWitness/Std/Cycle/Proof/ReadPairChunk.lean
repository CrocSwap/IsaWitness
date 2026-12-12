/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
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

import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
public section
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Regime IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem pairChunk_success {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned : Bool)
    (I : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (pairSize : n = 8 ∨ n = 16)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (abort : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (AArch64_MemSingle_read__1 va n acc aligned true) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) := by
  unfold AArch64_MemSingle_read__1
  have sizeOk : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.assert (s := s) (P := fun _ t => t = s) sizeOk rfl)) fun _ t same => ?_
  subst t
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) (fun label => FrameOk.map _ (FrameOk.undefBvAt label _)))
    (fun _ _ f => f))) fun initial v entry => ?_
  have J := inScope_same_regs_mem I entry.1 entry.2.1
  have hmem : memOf v = memOf s := by unfold memOf; rw [entry.2.1]
  have lse : HaveLSE2Ext () v = .ok true v := by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, entry.1, M.lse2]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨true, v, lse, rfl, rfl⟩ : Runs (HaveLSE2Ext ()) v (fun b t => b = true ∧ t = v))) fun _ t enabled => ?_
  obtain ⟨rfl, fixed⟩ := enabled
  subst t
  simp only [ite_true]
  have le : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  have allIn : AllInAlignedQuantity va n 16 v = .ok true v := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ v = .ok () v by rw [le]; rfl)]
    exact congrArg (fun b => EStateM.Result.ok b v) quantity
  have mte : HaveMTE2Ext () v = .ok false v := by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, entry.1, M.noMTE2]
  -- The three prefixes read the quantity, MTE enable, and translation in sequence.
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨true, v, allIn, Runs.assert rfl rfl⟩ : Runs _ v (fun _ t => t = v))) fun _ t same => ?_
  subst t
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨false, v, mte, Runs.pure ⟨rfl, rfl⟩⟩ :
      Runs (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked)) v (fun b t => b = false ∧ t = v)))
    fun _ t same => ?_
  obtain ⟨rfl, fixed⟩ := same
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (translateAddress J (data.elim Or.inl (fun h => Or.inr (Or.inr h))) aligned _)) fun ad translated proof => ?_
  obtain ⟨alt, member, events, agrees, walk, _⟩ := proof
  simp only [hmem] at member
  obtain ⟨pa, attrs, ng, gp, success, regular, noWrap, present⟩ := allGood alt member
  rw [success] at agrees
  obtain ⟨_, status, actualPA, _, _⟩ := agrees
  have noFault : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  have dataBase : leafBase acc (translate c (memOf v) (accessOf acc aligned) va) v = v := by
    unfold leafBase
    split
    · exact regsAt_data (by rcases data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [dataBase] at walk
  have walkS : FrameUpd c.ee s translated events alt.update := by
    simpa only [List.nil_append] using entry.ev.then_upd walk
  have noTags : featureAt translated.regs .FEAT_MTE2 = false := walkS.1 ▸ M.noMTE2
  have quiet : Register.SPESampleInFlight.get translated.regs = false := walkS.1 ▸ I.noSPE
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
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefBool) (fun _ _ f => f))) fun seed before atomicDraw => ?_
  have regs := atomicDraw.1.trans walkS.1
  refine normalOrTakenWith_bind (orderedAtomicChoice_with_terminal va ad acc aligned true seed before ordered I.plain.2.2.2.1
    (fun t same => abort t (same.trans regs))) fun atomic chosen permit => ?_
  obtain ⟨rfl, atomicFrame⟩ := permit
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefPMRS) (fun _ _ f => f))) fun initStatus ready statusDraw => ?_
  have whole := walkS.then_frame ((atomicDraw.trans atomicFrame).trans statusDraw)
  have actualRegular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false := by rw [actualPA]; exact regular
  have actualPresent : ∀ i < n, ∃ b, ready.mem.get? (ad.paddress.address.toNat + i) = some b := by
    rw [whole.2.1, actualPA]
    exact fun i hi => Option.isSome_iff_exists.mp (present i hi)
  have bound : 0 < n := by omega
  have noPair : (true : Bool) = true → n = 8 ∨ n = 16 := fun _ => pairSize
  have transfer := transferRead_run (s := ready) (ad := ad) (acc := acc) aligned true true initStatus initial
    bound noPair (actualPA ▸ noWrap) actualRegular actualPresent
  change NormalOrTakenWith terminal (readSinglePhysical ad n acc aligned true true initStatus initial) ready _
  rw [transferRead_eq _ _ _ _ _ _ _ _ bound noPair]
  refine normalOrTakenWith_of_run (transfer.mono fun result final ⟨frame, bytes⟩ => ?_)
  refine ⟨alt, member, pa, attrs, ng, gp, success, frame.regs.trans whole.1, frame.mem.trans whole.2.1,
    ?_, frame.choice.trans whole.2.2.2.1, frame.cycles.trans whole.2.2.2.2.1,
    frame.output.trans whole.2.2.2.2.2.1, frame.tags.trans whole.2.2.2.2.2.2⟩
  simpa only [whole.2.1, actualPA] using bytes

theorem pairChunk_terminal {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n) (pairSize : n = 8 ∨ n = 16)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    Runs (AArch64_MemSingle_read__1 va n acc aligned true) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) ∨
      ∃ t, AArch64_MemSingle_read__1 va n acc aligned true s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine pairChunk_success aligned scope data memory width quantity pairSize ?_ ordered entry
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ram, bound, bytes⟩ := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ram, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact .inr (memSingleRead_fault_taken_with_terminal terminal s va n acc aligned true width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_with_terminal scope data aligned faults (entry s rfl)))

end IsaWitness.Std.Translate.Proof
end
