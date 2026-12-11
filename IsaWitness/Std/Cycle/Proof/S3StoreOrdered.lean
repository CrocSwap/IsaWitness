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

/-!
# S3 write side: ordered stores (store-release), single quantity and alignment fault

An ordered plain store (`Mem_set`, acquire/release descriptor, GPR) at a call state `u` of the instruction
started at `sX` either completes keeping `ExecInvW W sX`, or takes a data abort into `ReadAbortDone W sX`.

**Memory-aware copies.** The private chains of `UserView.DecodeEL0.OrderedTerminal` hand their abort continuation
only the abort state's registers. An outcome measured from `sX` needs the abort state's memory too
(`TakenInv sX`). The lemmas below are copies of those chains (`alignmentAbort_taken_with_terminal`,
`memSet2_alignmentFault_taken_with_terminal`, `orderedAtomicChoice_with_terminal`,
`storeOrderedChunk_okTranslation_with_terminal`, `atomicStoreChunk_normal_or_fault_with_terminal`,
`atomicStore_quantity_with_terminal`) with the continuation replaced by `ExecInvW W sX` at the current state: an
abort then goes through `dataAbort_entry_inv` (any abort state that is a frame of an `ExecInvW` state, or the
walk's update of one: `execInvW_walkUpdate`). They are kept local because changing `OrderedTerminal` in place
rebuilds 114 modules (owner's decision). The crossing (byte-chunk) case is not covered here.

Tags: the chunk store keeps tags by its `StorePost` (S1 amendment, signed by Doug 2026-12-10: `StorePost` carries `s'.tags = s.tags`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false

public section

/-- `TakenInv` from `ExecInvW`. -/
theorem takenInv_of_execInvW {W : Footprint} {sX s : State} (h : ExecInvW W sX s) : Cycle.TakenInv sX s :=
  (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 h).1).1).2.2.2.2.2

/-- **A walk's own descriptor update keeps `ExecInvW`.** A state with `s`'s registers and tags whose memory is
`s`'s with the update of an alternative of a walk from `s` applied. -/
theorem execInvW_walkUpdate {W : Footprint} {sX s t : State} (h : ExecInvW W sX s) {va : BitVec 64}
    {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c) {alt : Translate.Alt}
    (member : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts) (hr : t.regs = s.regs)
    (hm : t.mem = Translate.applyUpdate c.ee s.mem alt.update) (ht : t.tags = s.tags) : ExecInvW W sX t := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 h
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  have hcfgX : Translate.cfgAt sX va = some c := (h5 va).symm.trans hcfg
  have hInv : Cycle.TakenInv sX t := by
    cases hu : alt.update with
    | none => exact Cycle.takenInv_congr (by rw [hm, hu]; rfl) ht h6
    | some upd => exact Cycle.takenInv_update_at h6 hcfgX member hu ht (by rw [hm, hu])
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2 ⟨UserView.Decode.cycleExecReady_sameRegs hr h1, hr ▸ h2,
    hr ▸ h3, hr ▸ h4, fun va' => (Translate.Proof.cfgAt_regs_only s t va' hr).trans (h5 va'), hInv⟩, hr ▸ hAgree⟩,
    hr ▸ hres⟩

end

end IsaWitness.Std.Cycle.Proof

open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Regime IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem alignmentAbort_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) (acc : AccessDescriptor)
    (va : BitVec 64) (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false) :
    ∃ final, (AlignmentFault acc >>= AArch64_Abort va) s = .error (.User (.Error_ExceptionTaken ())) final ∧
      Cycle.Proof.ReadAbortDone W sX final := by
  obtain ⟨fault, before, record, shape, access, frame⟩ := alignmentFault_record acc s noLs64
  have hB : Cycle.Proof.ExecInvW W sX before := Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
  obtain ⟨final, taken, ended⟩ := Cycle.Proof.dataAbort_entry_inv hW ha64 hB va acc data fault before shape access
    rfl rfl (Cycle.Proof.takenInv_of_execInvW hB)
  exact ⟨final, (bind_okS record).trans taken, ended⟩


private theorem memSet2_alignmentFault_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (pair highFirst : Bool) (value : BitVec (n * 8))
    (guard : alignmentAbortGuard s va n acc pair)
    (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (h : Cycle.Proof.ExecInvW W sX s) :
    ∃ final, Mem_set__2 va n acc pair highFirst value s = .error (.User (.Error_ExceptionTaken ())) final ∧ Cycle.Proof.ReadAbortDone W sX final := by
  let Taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ Cycle.Proof.ReadAbortDone W sX final
  change Taken (Mem_set__2 va n acc pair highFirst value s)
  unfold Mem_set__2
  dsimp only
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
    (fun _ _ f => f)) fun _ t first => ?_
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
    (fun _ _ f => f)) fun _ u second => ?_
  have ready :=  first.trans second
  refine result_after_ok (P := Taken) (guard u ready) fun _ cut ran => ?_
  obtain ⟨rfl, cutFrame⟩ := ran
  simp only [ite_true]
  have hcut := ready.trans cutFrame
  obtain ⟨final, taken, ended⟩ := alignmentAbort_mem hW ha64
    (Cycle.Proof.execInvW_same hcut.1 hcut.2.1 hcut.2.2.2.2.2.2 h) acc va noLs64 data
  exact ⟨final, IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken, ended⟩

private theorem orderedAtomicChoice_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (va : BitVec 64) (ad : AddressDescriptor) (acc : AccessDescriptor)
    (aligned pair seed : Bool) (s : State) (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (h : Cycle.Proof.ExecInvW W sX s) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (transferAtomic va ad acc aligned pair seed) s (fun v t => v = true ∧ Frame s t) := by
  unfold transferAtomic
  simp only [ordered, ite_true]
  split
  · exact Or.inl ⟨true, s, rfl, rfl, Frame.refl s⟩
  · cases aligned
    · simp only [Bool.not_false, ite_true, bind_assoc]
      have chooses : FrameOk (ConstrainUnpredictableBool .Unpredictable_MISALIGNEDATOMIC) := by
        unfold ConstrainUnpredictableBool
        exact FrameOk.bind (FrameOk.occ 514) FrameOk.undefBool
      refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk chooses (fun _ _ f => f))) fun permit cut frame => ?_
      cases permit
      · simp only [Bool.not_false, ite_true, pure_bind]
        obtain ⟨final, taken, ended⟩ := alignmentAbort_mem hW ha64
          (Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h) acc va noLs64 data
        exact .inr ⟨final, by rw [← bind_assoc]; exact IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken, ended⟩
      · exact Or.inl ⟨true, cut, rfl, rfl, frame⟩
    · exact Or.inl ⟨true, s, rfl, rfl, Frame.refl s⟩

/-- `orderedBigEndian_run` for any access whose byte-order query is the GPR one (GPR or ASIMD). -/
private theorem ordBigEndianD_run {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (be : BigEndian acc.acctype = BigEndian .AccessType_GPR)
    (little : runVal (BigEndian acc.acctype) s = some false) (regs : t.regs = s.regs) :
    BigEndian acc.acctype t = .ok false (LdstKit.bigEndState t) := by
  rw [be] at little ⊢
  have initial := LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0
  unfold runVal at little
  rw [initial] at little
  have atCut := LdstKit.bigEndian_run t (regs.symm ▸ scope.execEL0) (regs.symm ▸ scope.aarch64)
    (regs.symm ▸ scope.noA32) (regs.symm ▸ scope.aa64el0)
  have eq : LdstKit.bigEnd t.regs = false := by rw [regs]; exact Option.some.inj little
  rwa [eq] at atCut

private theorem storeOrderedChunk_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned : Bool) (value : BitVec (n * 8))
    (I : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (h : Cycle.Proof.ExecInvW W sX s) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_set__1 va n acc aligned false value) s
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
  have hStage : Cycle.Proof.ExecInvW W sX stage := by
    have hT : Cycle.Proof.ExecInvW W sX translated :=
      Cycle.Proof.execInvW_walkUpdate h I.cfg member walked.1 walked.2.1 walked.2.2.2.2.2.2
    have fr := statusDraw.trans atomicDraw
    exact Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 hT
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rcases data with h | h <;> rw [h] <;> rfl
  refine normalOrTakenWith_bind (orderedAtomicChoice_mem hW ha64 va ad acc aligned false seed stage ordered I.plain.2.2.2.1
    notIfetch hStage) fun atomic chosen permit => ?_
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

private theorem atomicStoreChunkD_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (memory : MemPremises s)
    (aligned : Bool) (value : BitVec (n * 8)) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n (Sail.BitVec.castWidth value) t) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rcases data with h | h <;> rw [h] <;> rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rcases data with h | h <;> rw [h] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine storeOrderedChunk_mem hW ha64 aligned value scope data memory width quantity ?_ ordered h
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    exact ⟨pa, attrs, ng, gp, outcome,
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
  · exact .inr (memSingleSet_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va n acc aligned false value
      width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))


private theorem atomicStoreD_quantity_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (isWrite : acc.write = true) (h : Cycle.Proof.ExecInvW W sX s) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc false false value) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  let aligned := IsAligned__1 va n
  have be : BigEndian acc.acctype = BigEndian .AccessType_GPR := by
    rcases data with h | h <;> rw [h]
    rfl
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
  have endian := ordBigEndianD_run scope be little prep.1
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
  have hA : Cycle.Proof.ExecInvW W sX after := Cycle.Proof.execInvW_same ready.1 ready.2.1 ready.2.2.2.2.2.2 h
  have notFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rcases data with h | h <;> rw [h] <;> rfl
  have isWriteAcc : (accessOf acc aligned).write = true := isWrite
  rcases atomicStoreChunkD_mem hW ha64 hA currentScope data (orderedMemPremises scope memory ready.1)
    aligned value quantity width ordered (by rw [sameMem]; exact backing) with ⟨⟨⟩, done, result, post⟩ | fault
  · exact Or.inl ⟨(), done, result, Cycle.Proof.execInvW_storePost hB hA currentScope.cfg notFetch isWriteAcc
      (Cycle.Proof.storePage_of_quantity width quantity) post (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)⟩
  · exact Or.inr fault

/-- `atomicStoreChunkD_mem` for a GPR access (the signature its callers use). -/
private theorem atomicStoreChunk_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (aligned : Bool) (value : BitVec (n * 8)) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n (Sail.BitVec.castWidth value) t) :=
  atomicStoreChunkD_mem hW ha64 h scope (.inl gpr) memory aligned value quantity width ordered backed

/-- `atomicStoreD_quantity_mem` for a GPR access (the signature its callers use). -/
private theorem atomicStore_quantity_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (isWrite : acc.write = true) (h : Cycle.Proof.ExecInvW W sX s) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc false false value) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) :=
  atomicStoreD_quantity_mem hW ha64 hB scope (.inl gpr) (by rw [gpr]; rfl) memory value width quantity ordered
    little guard backing isWrite h

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false

public section

/-- **The ordered store call obligation, single quantity.** At a call state `u` (`ExecInvW W sX u`), an ordered
plain GPR store (`Mem_set`, acquire/release descriptor) inside one 16-byte quantity, with backed non-MMIO success
alternatives, either completes keeping `ExecInvW W sX` or takes a data abort (translation fault, alignment fault,
or misaligned-atomic choice) into `ReadAbortDone W sX`. The chunk store's tags are a premise. -/
theorem memSetOrderedQ_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (isWrite : acc.write = true) (memory : Mem.Store.MemPremises u) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (quantity : Mem.Store.inQuantity16 va n)
    (whole : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc value u) := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.orderedAlignment_run (n := n) c scope frame memory gpr
    exclusive atomic noRcw ordered (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have allOrdered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true := by
    simp only [exclusive, atomic, Bool.false_or]
    simpa only [Bool.or_assoc] using ordered
  have raw : Translate.Proof.NormalOrTakenWith (ReadAbortDone W sX) (Mem_set__2 va n acc false false value) u
      (fun _ t => ExecInvW W sX t) := by
    cases fault : Translate.Proof.orderedAlignmentFault u va n
    · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
      exact Translate.Proof.atomicStore_quantity_mem hW ha64 hB scope gpr memory value width quantity allOrdered
        little good whole isWrite h
    · exact .inr (Translate.Proof.memSet2_alignmentFault_mem hW ha64 false false value
        (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
        scope.plain.2.2.2.1 data h)
  have hrun : Mem_set va n acc value u = Mem_set__2 va n acc false false value u := by
    unfold Mem_set
    simp only [Sail.BitVec.castWidth_eq]
  rw [hrun]
  rcases raw with ⟨⟨⟩, t, written, hfin⟩ | ⟨tE, taken, hdone⟩
  · rw [written]
    exact (runOK2_ok _ _).2 hfin
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end


end IsaWitness.Std.Cycle.Proof
