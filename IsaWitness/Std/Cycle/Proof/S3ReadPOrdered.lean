module
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
import all IsaWitness.Std.Cycle.Proof.S3StraddleRead
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run

/-! # Ordered `.readP` outside the AdvSIMD halves (plan item 3.7, decision 113 P4c)

`Mem_read__1 va n acc pair` is `Mem_read__2 va n acc pair false`; `pair` changes only the alignment granule of the
gate (`n / 2` for a pair) and, in `AArch64_MemSingle_read__1`, the single-copy atomicity of a plain aligned access,
which an ordered access never reaches. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem ordReadChunkOkP_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned pair : Bool)
    (I : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (M : MemPremises s) (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va n acc aligned pair) s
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
  refine normalOrTakenWith_bind (ordReadChoice_mem hW ha64 va ad acc aligned pair seed before ordered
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
private theorem ordReadChunkP_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (aligned pair : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va n acc aligned pair) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) := by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine ordReadChunkOkP_mem hW ha64 h aligned pair scope data.data memory width quantity ?_ (ordAll ordered)
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ram, bound, bytes⟩ := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ram, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact .inr (memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va n acc aligned pair
      width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data.data aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

private theorem ordGateP_run {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (pair : Bool)
    (c : Cfg) (scope : InScope s va acc c) (current : Frame s t) (memory : MemPremises s)
    (notGcs : (acc.acctype == .AccessType_GCS) = false) (exclusive : acc.exclusive = false)
    (atomic : acc.atomicop = false) (noRcw : acc.rcw = false) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (bound : n ≤ 16) :
    Runs (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = (!IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) &&
        (_get_SCTLRType_nAA (LdstKit.sctlr0 s.regs) == 0#1) && !inQuantity16Flag va n) ∧ Frame t u) := by
  cases aligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
  · have prem : MemPremises t :=
      ⟨current.1 ▸ memory.lse2, current.1 ▸ memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) current.1).trans memory.noAlignCheck⟩
    have guard := ordUnalignedD_run (s := t) (va := va) (current.1.symm ▸ scope.execEL0)
      (current.1.symm ▸ scope.noA32) (current.1.symm ▸ scope.aa64el0) prem notGcs noRcw scope.plain.2.2.2.1 bound
    simp only [aligned, Bool.not_false, ite_true, Bool.true_and]
    refine guard.mono fun b u ⟨result, frame⟩ => ⟨?_, frame⟩
    simp only [exclusive, atomic, Bool.false_or, Bool.false_eq_true, ite_false, ordered, Bool.true_and,
      current.1] at result
    cases naa : _get_SCTLRType_nAA (LdstKit.sctlr0 s.regs) == 0#1 <;> simpa only [naa, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ite_false, ite_true] using result
  · simp only [aligned, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact Runs.pure ⟨rfl, Frame.refl t⟩

private theorem ordReadP_quantity_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (pair : Bool)
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (memory : MemPremises s) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)))) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc pair false) s
      (fun _ t => ∃ v : BitVec (n * 8),
        ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)))) va) c.ee n v t) := by
  let aligned := IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
  have notNV : (acc.acctype == .AccessType_NV2) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have pre : LdstKit.BigEnd.bigEndPre s.regs := ⟨scope.execEL0, scope.aarch64, scope.noA32, scope.aa64el0⟩
  have le : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    rw [LdstKit.BigEnd.bigEndian_run' _ notNV s pre] at little
    exact Option.some.inj little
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
  have chunk := ordReadChunkP_mem hW ha64 (Cycle.Proof.execInvW_same ready.1 ready.2.1 ready.2.2.2.2.2.2 h)
    currentScope data (orderedMemPremises scope memory ready.1) aligned pair quantity width ordered
    (by rw [sameMem]; intro alt member pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt member pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault, ended⟩
  · rw [sameMem] at post
    have post0 := ReadPost.before ready post
    have same : done.regs = s.regs := by
      obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post0
      exact same
    have endian : BigEndian acc.acctype done = .ok false (LdstKit.BigEnd.bigEndState done) := by
      rw [LdstKit.BigEnd.bigEndian_run' _ notNV done (by rw [same]; exact pre), same, le]
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.BigEnd.bigEndState done, ?_, v, ReadPost.after post0 (frame_bigEndState done)⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault], ended⟩

/-- `ordRead_cross_mem` for a GPR or ASIMD access outside the two-halves branch. -/
private theorem ordReadP_cross_memV {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : DataLoadAcc acc)
    (memory : MemPremises s) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false) (crosses : ¬ inQuantity16 va n)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      WalkUpdated c acc va n s.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem ∧
        WalkUpdated c acc va n s.mem t.mem) := by
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    guard width pair misaligned crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem ∧
      WalkUpdated c acc va n s.mem t.mem) ⟨h, ⟨fun _ _ => rfl, fun _ => id⟩, .refl⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2.1,
      by rw [fr.2.1]; exact st.2.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag t regs ⟨hT, stable, walked⟩
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    rcases ordReadChunk_mem hW ha64 hT current data currentMem flag quantity (.inl rfl) ordered
      (backing i hi flag t regs stable walked) with ⟨value, after, completed, post⟩ | ⟨after, fault, ended⟩
    · have hrun : AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc flag t = .ok value after := by
        unfold AArch64_MemSingle_read
        simp only [Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
      have hF : Cycle.Proof.ExecInvW W sX after :=
        Cycle.Proof.execInvW_readPostNT hT current.cfg post
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, hrun, sameRegs.trans regs, hF, ⟨?_, ?_⟩, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
      · obtain ⟨alt, member, _, _, _, _, _, _, memEq, -⟩ := post
        rw [memEq]
        exact .step flag i hi member walked
    · exact Or.inr ⟨after, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], ended⟩
  exact raw

/-- The crossing byte loop under a given guard, its first byte's walk only faulting: the data abort at that byte. -/
private theorem memRead2Lane0P_guarded {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false) (crosses : ¬ inQuantity16 va n)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u)) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc pair false) s (fun _ _ => False) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  refine memRead2_lane0Fault (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory guard width pair
    misaligned crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ t.mem = s.mem) ⟨h, rfl⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, fr.2.1.trans st.2⟩) ?_
  intro aligned t regs ⟨hT, hm⟩
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  have current : InScope t va acc c := inScope_transport scope regs (by rw [hmem]) (fun x hx => by rw [hm]; exact hx)
  have currentMem : MemPremises t :=
    ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have width1 : (1 : Nat) = 1 ∨ (1 : Nat) = 2 ∨ (1 : Nat) = 4 ∨ (1 : Nat) = 8 ∨ (1 : Nat) = 16 := Or.inl rfl
  have quantity : inQuantity16 va 1 := inQuantity16_of_aligned (Or.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
  obtain ⟨final, fault, terminalAt⟩ := memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX)
    t va 1 acc aligned false width1 quantity currentMem.lse2 currentMem.noMTE2
    (translateData_fault_taken_mem current data.data aligned (faults _ aligned)
      (Cycle.Proof.readAbort_entry hW ha64 hT aligned current notIfetch))
  exact ⟨final, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], terminalAt⟩

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The `.readP` call obligation for an ordered GPR or ASIMD read, single or pair, outside the AdvSIMD halves
branch** (plan item 3.7, decision 113 P4c). As `memRead_orderedData_runOK2V` for `Mem_read__1 va n acc pair`: the
ordered gate at the pair's alignment granule (`n / 2`) faults, or the read runs as one chunk inside a 16-byte
quantity, or byte by byte. A crossing access must miss its granule (`misaligned`): a pair aligned to its half takes
the two-halves branch (`PairCrossReadArgs`). -/
theorem memReadP_orderedData_runOK2V {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (pair : Bool) (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (dataAcc : Mem.Store.DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (misaligned : ¬ Mem.Store.inQuantity16 va n →
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (whole : Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc
        (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)))) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ReadBacked n pa {u with mem := Translate.applyUpdate c.ee u.mem alt.update})
    (lanes : ¬ Mem.Store.inQuantity16 va n → ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (bytes : ¬ Mem.Store.inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := Translate.applyUpdate c.ee t.mem alt.update}) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hread : Mem_read__1 va n acc pair u = (Sail.BitVec.castWidth <$> Mem_read__2 va n acc pair false) u := by
    unfold Mem_read__1
    simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordGateP_run (n := n) pair c scope frame
    memory notGcs dataAcc.plain.1 dataAcc.plain.2.1 dataAcc.plain.2.2 ordered
    (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have taken_ok : ∀ tE, Mem_read__1 va n acc pair u = .error (.User (.Error_ExceptionTaken ())) tE →
      ReadAbortDone W sX tE →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
    intro tE hrun hdone
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩
  cases fault : (!IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) &&
      (_get_SCTLRType_nAA (LdstKit.sctlr0 u.regs) == 0#1) && !Translate.Proof.inQuantity16Flag va n)
  · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
    by_cases qty : Mem.Store.inQuantity16 va n
    · rcases Translate.Proof.ordReadP_quantity_mem hW ha64 h pair scope dataAcc noHalves memory width qty ordered
        little good (whole qty) with ⟨v, t, run2, w, post⟩ | ⟨tE, taken, hdone⟩
      · have hrun : Mem_read__1 va n acc pair u = .ok v t := by
          rw [hread]; simp only [Functor.map, EStateM.map, run2, Sail.BitVec.castWidth_eq]
        rw [hrun]
        exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
      · exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone
    · obtain ⟨nonByte, -⟩ := Translate.Proof.orderedCross_width width qty
      have mis := misaligned qty
      rcases Translate.Proof.ordReadP_cross_memV hW ha64 h scope (lanes qty) noHalves dataAcc memory ordered nonByte
        pair mis qty (fun t frame => by simpa only [mis, Bool.not_false, ite_true] using good t frame)
        (bytes qty) with ⟨v, t, run2, _, hfin, _⟩ | ⟨tE, taken, hdone⟩
      · have hrun : Mem_read__1 va n acc pair u = .ok v t := by
          rw [hread]; simp only [Functor.map, EStateM.map, run2, Sail.BitVec.castWidth_eq]
        rw [hrun]
        exact (runOK2_ok _ _).2 hfin
      · exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone
  · obtain ⟨tE, taken, hdone⟩ := Translate.Proof.ordMemRead2_alignmentFault_mem hW ha64 pair false
      (fun t frame => by simpa only [fault] using gate t frame) scope.plain.2.2.2.1 notIfetch h
    exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone


/-- `Mem_read__1` at `pair = false` is `Mem_read`. -/
theorem memRead1_false_eq (va : BitVec 64) {n : Nat} (acc : AccessDescriptor)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_read__1 va n acc false = Mem_read va n acc := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold Mem_read__1 Mem_read
  simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind]

/-- **Straddle `.readP` call obligation, ordered, single or pair** (plan items 3.6 / 3.7): as
`memRead_ordered_lane0_runOK2` for `Mem_read__1 va n acc pair`, an access crossing a 16-byte quantity and missing its
alignment granule. -/
theorem memReadP_ordered_lane0_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (pair : Bool) (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (dataAcc : Mem.Store.DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (memory : Mem.Store.MemPremises u)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hread : Mem_read__1 va n acc pair u = (Sail.BitVec.castWidth <$> Mem_read__2 va n acc pair false) u := by
    unfold Mem_read__1
    simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordGateP_run (n := n) pair c scope frame
    memory notGcs dataAcc.plain.1 dataAcc.plain.2.1 dataAcc.plain.2.2 ordered
    (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have taken_ok : ∀ tE, Mem_read__1 va n acc pair u = .error (.User (.Error_ExceptionTaken ())) tE →
      ReadAbortDone W sX tE →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
    intro tE hrun hdone
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩
  cases fault : (!IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) &&
      (_get_SCTLRType_nAA (LdstKit.sctlr0 u.regs) == 0#1) && !Translate.Proof.inQuantity16Flag va n)
  · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
    obtain ⟨nonByte, -⟩ := Translate.Proof.orderedCross_width width crosses
    rcases Translate.Proof.memRead2Lane0P_guarded hW ha64 h scope faults noHalves dataAcc memory nonByte pair
      misaligned crosses (fun t frame => by simpa only [misaligned, Bool.not_false, ite_true] using good t frame)
      with ⟨_, _, _, hfalse⟩ | ⟨tE, taken, hdone⟩
    · exact hfalse.elim
    · exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone
  · obtain ⟨tE, taken, hdone⟩ := Translate.Proof.ordMemRead2_alignmentFault_mem hW ha64 pair false
      (fun t frame => by simpa only [fault] using gate t frame) scope.plain.2.2.2.1 notIfetch h
    exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone

end

end IsaWitness.Std.Cycle.Proof
