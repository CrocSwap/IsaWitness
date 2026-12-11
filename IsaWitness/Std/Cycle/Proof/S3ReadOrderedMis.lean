/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
public import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3: ordered (acquire) GPR data reads at any alignment

`S3ReadOrdered.memRead_ordered_runOK2` needs an ordered access to be aligned. Ordered reads reach `Mem_read` with an
arbitrary address, so this module covers every alignment for an ordered GPR read, along the model's three paths
(`orderedAlignmentFault`, `AllInAlignedQuantity`):

* the access fits in one 16-byte quantity (aligned, or misaligned under FEAT_LSE2): one chunk read. A misaligned
  chunk passes the model's `MISALIGNEDATOMIC` choice, which either permits the access or takes an alignment abort;
* the access crosses a quantity and `SCTLR.nAA = 0`: alignment data abort;
* the access crosses a quantity and `SCTLR.nAA = 1`: the byte-by-byte read, each byte again through the choice.

Every taken path ends in `ReadAbortDone`; every normal path keeps `ExecInvW`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem ordAll {acc : AccessDescriptor} (o : (acc.acqsc || acc.acqpc || acc.relsc) = true) :
    (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true := by
  cases hx : acc.exclusive <;> cases ha : acc.atomicop <;> simp only [Bool.true_or, Bool.false_or] <;>
    simpa only [Bool.or_assoc] using o

private theorem ordReadAbort_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) (acc : AccessDescriptor)
    (va : BitVec 64) (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false) :
    ∃ final, (AlignmentFault acc >>= AArch64_Abort va) s = .error (.User (.Error_ExceptionTaken ())) final ∧
      Cycle.Proof.ReadAbortDone W sX final := by
  obtain ⟨fault, before, record, shape, access, frame⟩ := alignmentFault_record acc s noLs64
  have hB : Cycle.Proof.ExecInvW W sX before := Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
  obtain ⟨final, taken, ended⟩ := Cycle.Proof.dataAbort_entry_inv hW ha64 hB va acc data fault before shape access
    rfl rfl (Cycle.Proof.takenInv_of_execInvW hB)
  exact ⟨final, (bind_okS record).trans taken, ended⟩

private theorem ordMemRead2_alignmentFault_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (pair highFirst : Bool) (guard : alignmentAbortGuard s va n acc pair)
    (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (h : Cycle.Proof.ExecInvW W sX s) :
    ∃ final, Mem_read__2 va n acc pair highFirst s = .error (.User (.Error_ExceptionTaken ())) final ∧
      Cycle.Proof.ReadAbortDone W sX final := by
  let Taken (result : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ Cycle.Proof.ReadAbortDone W sX final
  change Taken (Mem_read__2 va n acc pair highFirst s)
  unfold Mem_read__2
  dsimp only
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
    (fun _ _ f => f)) fun _ t first => ?_
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
    (fun _ _ f => f)) fun _ u second => ?_
  have ready := first.trans second
  refine result_after_ok (P := Taken) (guard u ready) fun _ cut ran => ?_
  obtain ⟨rfl, cutFrame⟩ := ran
  simp only [ite_true]
  have hcut := ready.trans cutFrame
  obtain ⟨final, taken, ended⟩ := ordReadAbort_mem hW ha64
    (Cycle.Proof.execInvW_same hcut.1 hcut.2.1 hcut.2.2.2.2.2.2 h) acc va noLs64 data
  exact ⟨final, IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken, ended⟩

private theorem ordReadChoice_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (va : BitVec 64) (ad : AddressDescriptor) (acc : AccessDescriptor)
    (aligned pair seed : Bool) (s : State)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (h : Cycle.Proof.ExecInvW W sX s) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (transferAtomic va ad acc aligned pair seed) s
      (fun v t => v = true ∧ Frame s t) := by
  unfold transferAtomic
  simp only [ordered, ite_true]
  split
  · exact Or.inl ⟨true, s, rfl, rfl, Frame.refl s⟩
  · cases aligned
    · simp only [Bool.not_false, ite_true, bind_assoc]
      have chooses : FrameOk (ConstrainUnpredictableBool .Unpredictable_MISALIGNEDATOMIC) := by
        unfold ConstrainUnpredictableBool
        exact FrameOk.bind (FrameOk.occ 514) FrameOk.undefBool
      refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk chooses (fun _ _ f => f)))
        fun permit cut frame => ?_
      cases permit
      · simp only [Bool.not_false, ite_true, pure_bind]
        obtain ⟨final, taken, ended⟩ := ordReadAbort_mem hW ha64
          (Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h) acc va noLs64 data
        exact .inr ⟨final, by rw [← bind_assoc]; exact IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken,
          ended⟩
      · exact Or.inl ⟨true, cut, rfl, rfl, frame⟩
    · exact Or.inl ⟨true, s, rfl, rfl, Frame.refl s⟩

/-- One ordered chunk read with a successful translation, any `aligned` flag. -/
private theorem ordReadChunkOk_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned : Bool)
    (I : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (M : MemPremises s) (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va n acc aligned false) s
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
  have lse : HaveLSE2Ext () v = .ok true v := by
    unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, entry.1, M.lse2]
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
  have mte : HaveMTE2Ext () v = .ok false v := by
    unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, entry.1, M.noMTE2]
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
  have tme : HaveTME () translated = .ok (featureAt translated.regs .FEAT_TME) translated := by
    rw [HaveTME, feature_run]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨_, _, tme, rfl⟩ : Runs _ translated (fun _ u => u = translated))) fun _ t same => ?_
  subst t
  simp only [I.plain.1, Bool.false_eq_true, ite_false, pure_bind, ite_self]
  have query : (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked) : SailM Bool) translated =
      .ok false translated := by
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
  have hT : Cycle.Proof.ExecInvW W sX translated :=
    Cycle.Proof.execInvW_walkUpdate h I.cfg member walkS.1 walkS.2.1 walkS.2.2.2.2.2.2
  have hBefore : Cycle.Proof.ExecInvW W sX before :=
    Cycle.Proof.execInvW_same atomicDraw.1 atomicDraw.2.1 atomicDraw.2.2.2.2.2.2 hT
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data with k | k <;> rw [k] <;> rfl
  refine normalOrTakenWith_bind (ordReadChoice_mem hW ha64 va ad acc aligned false seed before ordered
    I.plain.2.2.2.1 notIfetch hBefore) fun atomic chosen permit => ?_
  obtain ⟨rfl, atomicFrame⟩ := permit
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefPMRS) (fun _ _ f => f))) fun initStatus ready statusDraw => ?_
  have whole := walkS.then_frame ((atomicDraw.trans atomicFrame).trans statusDraw)
  have actualRegular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false := by
    rw [actualPA]; exact regular
  have actualPresent : ∀ i < n, ∃ b, ready.mem.get? (ad.paddress.address.toNat + i) = some b := by
    rw [whole.2.1, actualPA]
    exact fun i hi => Option.isSome_iff_exists.mp (present i hi)
  have bound : 0 < n := by omega
  have noPair : (false : Bool) = true → n = 8 ∨ n = 16 := fun h => False.elim (Bool.false_ne_true h)
  have transfer := transferRead_run (s := ready) (ad := ad) (acc := acc) aligned false true initStatus initial
    bound noPair (actualPA ▸ noWrap) actualRegular actualPresent
  change NormalOrTakenWith _ (readSinglePhysical ad n acc aligned false true initStatus initial) ready _
  rw [transferRead_eq _ _ _ _ _ _ _ _ bound noPair]
  refine normalOrTakenWith_of_run (transfer.mono fun result final ⟨frame, bytes⟩ => ?_)
  refine ⟨alt, member, pa, attrs, ng, gp, success, frame.regs.trans whole.1, frame.mem.trans whole.2.1,
    ?_, frame.choice.trans whole.2.2.2.1, frame.cycles.trans whole.2.2.2.2.1,
    frame.output.trans whole.2.2.2.2.2.1, frame.tags.trans whole.2.2.2.2.2.2⟩
  simpa only [whole.2.1, actualPA] using bytes

/-- One ordered chunk read, any `aligned` flag: a normal read with `ReadPost`, or a `ReadAbortDone` abort
(translation fault or the misaligned-atomic choice). -/
private theorem ordReadChunk_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) := by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine ordReadChunkOk_mem hW ha64 h aligned scope data.data memory width quantity ?_ (ordAll ordered)
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ram, bound, bytes⟩ := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ram, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact .inr (memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va n acc aligned false
      width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data.data aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

/-- The in-quantity ordered read (aligned, or misaligned under FEAT_LSE2). -/
private theorem ordRead_quantity_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s
      (fun _ t => ∃ v : BitVec (n * 8),
        ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va) c.ee n v t) := by
  let aligned := IsAligned__1 va n
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [gpr]; rfl
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641) (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
      (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _ u second => ?_
  have initial := frame.trans second
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u initial)) fun _ before result => ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have ready := initial.trans checked
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨true, before,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ before (fun v t => v = true ∧ t = before)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf before = memOf s := by unfold memOf; rw [ready.2.1]
  have chunk := ordReadChunk_mem hW ha64 (Cycle.Proof.execInvW_same ready.1 ready.2.1 ready.2.2.2.2.2.2 h)
    currentScope data (orderedMemPremises scope memory ready.1) aligned quantity width ordered
    (by rw [sameMem]; intro alt member pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt member pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault, ended⟩
  · rw [sameMem] at post
    have post0 := ReadPost.before ready post
    have same : done.regs = s.regs := by
      obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post0
      exact same
    have endian := orderedBigEndian_run scope gpr little same
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.bigEndState done, ?_, v, ReadPost.after post0 (frame_bigEndState done)⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault], ended⟩

/-- The quantity-crossing ordered read under `SCTLR.nAA = 1`: byte by byte, each byte an ordered chunk. -/
private theorem ordRead_cross_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (memory : MemPremises s) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (n : Int) = false) (crosses : ¬ inQuantity16 va n)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (laneTags : ∀ i < n, ∀ (aligned : Bool) (t t' : State) (v : BitVec (1 * 8)), t.regs = s.regs →
      AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned t = .ok v t' → t'.tags = t.tags) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) := by
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [gpr]; rfl
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    guard width false (by simpa only [Bool.false_eq_true, ite_false] using misaligned) crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) ⟨h, fun _ _ => rfl, fun _ => id⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag t regs ⟨hT, stable⟩
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    rcases ordReadChunk_mem hW ha64 hT current data currentMem flag quantity (.inl rfl) ordered
      (backing i hi flag t regs stable) with ⟨value, after, completed, post⟩ | ⟨after, fault, ended⟩
    · have hrun : AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc flag t = .ok value after := by
        unfold AArch64_MemSingle_read
        simp only [Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
      have hF : Cycle.Proof.ExecInvW W sX after :=
        Cycle.Proof.execInvW_readPost hT current.cfg post (laneTags i hi flag t after value regs hrun)
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, hrun, sameRegs.trans regs, hF, ?_, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
    · exact Or.inr ⟨after, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], ended⟩
  exact raw

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

end


end IsaWitness.Std.Cycle.Proof
