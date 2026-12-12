/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Arch.Fetch.SveFetchTransport
public import IsaWitness.Std.Arch.Memory.Internal.SveLoadSingle
public import IsaWitness.Std.Arch.Memory.Internal.SveLoadRead2
public import IsaWitness.Std.Arch.Memory.Internal.SveMemReadPair
public import IsaWitness.Std.Arch.Memory.Internal.SveStoreProof
public import IsaWitness.Std.Arch.Memory.Internal.SveStoreOrd
public import IsaWitness.Std.Arch.Memory.Internal.SveStoreUnaligned
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3StoreCall
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import all IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import IsaWitness.Std.Arch.Translate.Internal.PropsFault
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Arch.Translate.Internal.PropsAddr
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import IsaWitness.Std.Arch.Memory.Internal.StoreOrd
import IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Parts

/-!
# S3 SVE path: in-quantity data accesses over `DataKind` (decisions 274, 280)

The SVE contiguous loads and stores this lane covers make byte accesses (`Mem_read va 1 acc`,
`Mem_set va 1 acc v`, `acc.acctype = AccessType_SVE`). A byte is aligned and lies in one 16-byte quantity, so the
in-quantity call obligations are the whole S3 path for them. This module restates those obligations over
`Translate.InScopeV2` and the `DataKind` descriptors (GPR, SIMD&FP or SVE data), any width inside one quantity:

* `Exception.translateAddress_with_fault_shapeV2`, `Translate.Proof.translateData_fault_taken_memV2`,
  `Translate.Proof.readAlignmentGuard_of_unorderedV2`,
  `Translate.Proof.memSet2_data_quantity_fault_taken_with_terminalV2`: the abort-shape and fault-taken cores;
* `Cycle.Proof.readAbort_entryV2`, `memRead_fault_entryV2`, `memSet2_fault_entryV2`: the data-abort kinds;
* `Cycle.Proof.memRead_runOK2NTV2`, `memSet2_runOK2V2`, `memSet_runOK2V2`: the call obligations.

Each proof is its V1 namesake's, with the V2 lemmas of the Arch layer and one more case (SVE, which follows GPR)
in each split on the data kind. The V1 statements are unchanged. Crossing, pair, ordered, exclusive and straddling
accesses stay V1 (deferred until an SVE caller makes them).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Exception

set_option autoImplicit false

public section

/-- The actual returned descriptor supplies the abort's fault shape.
The translation alternatives determine the code and level. The model's
stage-1 and granule-protection fields come from its returned record. -/
theorem translateAddress_with_fault_shapeV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScopeV2 s va acc c) (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      let result := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ result.alts, ∃ events,
        Agrees s va acc c alt.outcome ad ∧
        FrameUpd c.ee (leafBase acc result s) u events alt.update ∧
        memAccesses events = accessesOf result alt.update ∧
        (IsFault ad = true → TranslationFaultShape ad.fault ∧ ad.fault.access = acc)) := by
  refine (translateAddress_with_fault_fieldsV2 scope scope.kind aligned size).mono fun ad _ post => ?_
  obtain ⟨alt, member, events, agree, frame, accesses, fields⟩ := post
  refine ⟨alt, member, events, agree, frame, accesses, ?_⟩
  intro fault
  cases chosen : alt.outcome with
  | ok pa attrs ng gp =>
    rw [chosen] at agree
    simp only [Agrees] at agree
    simp only [IsFault, agree.2.1] at fault
    cases fault
  | fault kind level =>
    rw [chosen] at agree
    simp only [Agrees] at agree
    obtain ⟨stage, gpc⟩ := fields kind level chosen
    have levelBound := translate_fault_level_bound c (memOf s) (accessOf acc aligned) va alt kind level member chosen
    refine ⟨⟨?_, ?_, ?_, stage, gpc, ?_⟩, agree.2.2.2⟩
    · rw [agree.2.1]
      cases kind <;> simp [FaultKind.code]
    · rw [agree.2.2.1]
      omega
    · rw [agree.2.2.1]
      omega
    · rw [agree.2.2.2]
      exact scope.plain.2.2.2.1

end

end IsaWitness.Std.Exception

open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof

set_option autoImplicit false

public section

/-- **Translation fault with the abort state's memory.** As `translateData_fault_taken_with_terminal`, with the
continuation `DataAbortEntryMem`. -/
theorem translateData_fault_taken_memV2 {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScopeV2 s va acc c)
    (dataKind : DataKind acc.acctype) (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (entry : DataAbortEntryMem terminal s va acc c aligned) :
    ∀ cut, Frame s cut → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n cut = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
  intro cut frame
  have scopeCut := inScope_same_regs_memV2 scope frame.1 frame.2.1
  obtain ⟨ad, beforeAbort, translated, alt, member, _, agrees, walked, _, abi⟩ :=
    Exception.translateAddress_with_fault_shapeV2 scopeCut aligned n
  have bytes : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
  have member' : alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts := by
    simpa only [bytes] using member
  obtain ⟨kind, level, outcome⟩ := faults alt member'
  rw [outcome] at agrees
  simp only [Agrees] at agrees
  have fault : IsFault ad = true := by
    rw [IsFault, agrees.2.1]
    cases kind <;> rfl
  obtain ⟨shape, access⟩ := abi fault
  have notFetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rcases dataKind with kind | kind | kind <;> rw [kind] <;> rfl
  have base : leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut = cut := by
    unfold leafBase
    split
    · exact regsAt_data notFetch _ _
    · rfl
  rw [base] at walked
  have abortRegs : beforeAbort.regs = s.regs := walked.1.trans frame.1
  have abortMem : beforeAbort.mem = applyUpdate c.ee s.mem alt.update := by rw [walked.2.1, frame.2.1]
  have abortTags : beforeAbort.tags = s.tags := walked.2.2.2.2.2.2.trans frame.2.2.2.2.2.2
  obtain ⟨final, taken, terminalAt⟩ :=
    entry ad.fault beforeAbort shape access abortRegs ⟨alt, member', abortMem⟩ abortTags
  exact ⟨ad, beforeAbort, translated, fault, final, taken, terminalAt⟩

private theorem readAlignmentGuard_of_unorderedV2 {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScopeV2 s va acc c)
    (data : DataLoadAccV2 acc) (memory : MemPremises s)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) : ReadAlignmentGuard s va n acc := by
  by_cases aligned : IsAligned__1 va n = true
  · exact readAlignmentGuard_of_aligned aligned
  · have misaligned : IsAligned__1 va n = false := by simpa only [Bool.not_eq_true] using aligned
    intro t frame
    simpa only [misaligned, Bool.not_false, ite_true] using
      (unalignedDataLoadFaults_runV2 scope data memory frame.1 unordered :
        Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))

theorem memSet2_data_quantity_fault_taken_with_terminalV2 {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScopeV2 s va acc c) (store : StoreAccV2 acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (v : BitVec (n * 8)) (pair : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) n st = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final) :
    ∃ final, Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
  let taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
  change taken (Mem_set__2 va n acc pair false v s)
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  rw [Mem_set__2.eq_def]
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame)) fun _ t frame => ?_
  refine result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw)) fun _ u draw => ?_
  have init := frame.trans draw
  have alignGuard : Runs (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) then AArch64_UnalignedAccessFaults acc va n else pure false)
      u (fun b before => b = false ∧ Frame u before) := by
    cases aligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
    · simpa only [aligned, Bool.not_false, ite_true] using
        (unalignedFaults_runV2 scope store memory init.1 (n := (n : Int)))
    · simpa only [aligned, Bool.not_true, Bool.false_eq_true, ite_false] using
        (Runs.pure ⟨rfl, Frame.refl u⟩ : Runs (pure false) u (fun b before => b = false ∧ Frame u before))
  refine result_after_ok (P := taken) alignGuard fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have checked := init.trans alignFrame
  rw [store.be, bind_okS (LdstKit.bigEndian_run before
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0))]
  have littleAt : LdstKit.bigEnd before.regs = false := by rw [checked.1]; exact hbe
  simp only [littleAt, Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQuantity : AllInAlignedQuantity va n 16 atStore = .ok true atStore := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ atStore = .ok () atStore by rw [n16]; rfl)]
    exact congrArg (fun result => EStateM.Result.ok result atStore) quantity
  have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool)
      atStore = .ok true atStore := by
    rw [bind_okS lseOn]
    simpa only [ite_true] using inQuantity
  rw [bind_okS query]
  simp only [ite_true]
  have sizeOk : ArmFull.assert (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16))
      "sail-inputs/03-v8_base.sail:28292.52-28292.53" atStore = .ok () atStore := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS sizeOk]
  exact memSingleSet_fault_taken_with_terminal terminal atStore va n acc (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) pair
    (Sail.BitVec.castWidth v) width quantity (by rw [total.1]; exact memory.lse2)
    (by rw [total.1]; exact memory.noMTE2) (fun cut last => translateFault cut (total.trans last))

end

end IsaWitness.Std.Translate.Proof

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof

open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.UserView.Decode

set_option autoImplicit false

public section

/-- **The data-abort continuation at a call state.** From a call state `u` of the instruction started at `sX`
(`ExecInvW W sX u`), an abort state with `u`'s registers and tags and the faulting walk's update applied to `u`'s
memory takes the data abort, ending in `ReadAbortDone W sX`. -/
theorem readAbort_entryV2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} (aligned : Bool)
    (scope : Translate.InScopeV2 u va acc c) (data : (acc.acctype == .AccessType_IFETCH) = false) :
    Translate.Proof.DataAbortEntryMem (ReadAbortDone W sX) u va acc c aligned := by
  intro fault before shape access bregs ⟨alt, member, bmem⟩ btags
  obtain ⟨hEI, _⟩ := execInvW_iff.1 h
  obtain ⟨hEW, _⟩ := execInv_iff.1 hEI
  obtain ⟨_, _, _, _, hcfgEq, hTI⟩ := execW_iff.1 hEW
  have hcfg : Translate.cfgAt sX va = some c := (hcfgEq va).symm.trans scope.cfg
  have hInvB : Cycle.TakenInv sX before := by
    cases hu : alt.update with
    | none => exact Cycle.takenInv_congr (by rw [bmem, hu]; rfl) btags hTI
    | some upd => exact Cycle.takenInv_update_at hTI hcfg member hu btags (by rw [bmem, hu])
  exact dataAbort_entry_inv hW ha64 h va acc data fault before shape access bregs btags hInvB

/-- **The read data-abort kind.** At a call state `u` of the instruction started at `sX`, a single-quantity data
load (`Mem_read`) whose translation faults takes the data abort, ending in `ReadAbortDone W sX`: the relaxed
outcome measured from `sX` and the cycle end. -/
theorem memRead_fault_entryV2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScopeV2 u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (dataAcc : Mem.Store.DataLoadAccV2 acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (faults : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ tE, Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE ∧ ReadAbortDone W sX tE := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases dataAcc.data with k | k | k <;> rw [k] <;> rfl
  exact Translate.Proof.memRead_quantity_fault_taken_with_terminal memory width noHalves
    (Translate.Proof.readAlignmentGuard_of_unorderedV2 scope dataAcc memory notOrdered) quantity
    (Translate.Proof.translateData_fault_taken_memV2 scope dataAcc.data (IsAligned__1 va n) faults
      (readAbort_entryV2 hW ha64 h (IsAligned__1 va n) scope data))

/-- **The store data-abort kind.** At a call state `u`, a single-quantity plain data store (`Mem_set__2 … false
false`) whose translation faults takes the data abort, ending in `ReadAbortDone W sX`. -/
theorem memSet2_fault_entryV2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScopeV2 u va acc c) (store : Mem.Store.StoreAccV2 acc) (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (faults : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ tE, Mem_set__2 va n acc false false v u = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ReadAbortDone W sX tE := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases store.gpr with k | k | k <;> rw [k] <;> rfl
  exact Translate.Proof.memSet2_data_quantity_fault_taken_with_terminalV2 scope store memory noHalves
    v false width quantity little
    (Translate.Proof.translateData_fault_taken_memV2 scope store.gpr (IsAligned__1 va n) faults
      (readAbort_entryV2 hW ha64 h (IsAligned__1 va n) scope data))

/-- **The read call obligation.** At a call state `u` (`ExecInvW W sX u`), a single-quantity data load
(`Mem_read`) with backed, non-MMIO success alternatives either completes keeping `ExecInvW W sX`, or takes a data
abort into `ReadAbortDone W sX`. Tags come from `ReadPost` (decision 12). -/
theorem memRead_runOK2NTV2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScopeV2 u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (dataAcc : Mem.Store.DataLoadAccV2 acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (backed : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have data : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold Translate.accessOf
    rcases dataAcc.data with kind | kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    data with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨value, final, completed, post⟩ :=
      Mem.Store.memRead2_quantitySingle_runV2 false scope dataAcc memory width quantity noHalves little
        (by intro ordered; rw [notOrdered] at ordered; cases ordered) readyChunks
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrun : Mem_read va n acc u = .ok value final := by
      rw [Mem_read.eq_def]
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    rw [hrun]
    exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
  · obtain ⟨tE, hrun, hdone⟩ := memRead_fault_entryV2 hW ha64 h scope noHalves width dataAcc notOrdered quantity
      memory faults
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [if_pos (by decide)]; exact hdone⟩

/-- **The single store call obligation.** At a call state `u` (`ExecInvW W sX u`), a single-quantity plain data
store (`Mem_set__2 … false false`) with backed, non-MMIO success alternatives either completes keeping
`ExecInvW W sX`, or takes a data abort into `ReadAbortDone W sX`. The tags of a completed store are a premise. -/
theorem memSet2_runOK2V2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScopeV2 u va acc c) (store : Mem.Store.StoreAccV2 acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc false false v u) := by
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := by
    intro al
    unfold Translate.accessOf
    rcases store.gpr with kind | kind | kind <;> rw [kind] <;> rfl
  have isWrite : ∀ al, (Translate.accessOf acc al).write = true := fun _ => store.write
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    (notFetch _) with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : Mem.Store.isAligned va n
    · have modelAligned := Mem.Store.isAligned1_false va n width aligned
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_unalignedQ_runV2 false v
        scope store memory width aligned quantity little (by simpa only [modelAligned] using chunks) noHalves
      rw [completed]
      exact (runOK2_ok _ _).2 (execInvW_storePost hB h scope.cfg (notFetch _) (isWrite _)
        (storePage_of_quantity width quantity) post (htags _ completed))
    · have modelAligned : IsAligned__1 va n = true :=
        Mem.Store.isAligned1_of va n (by omega)
          (by unfold Mem.Store.isAligned at aligned; simpa using aligned)
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_alignedTransfer_runV2 false false v
        scope store.gpr store.plain.2.1 memory width aligned quantity (by simp) little
        (by simpa only [modelAligned] using chunks) noHalves
      rw [completed]
      exact (runOK2_ok _ _).2 (execInvW_storePost hB h scope.cfg (notFetch _) (isWrite _)
        (storePage_of_quantity width quantity) post (htags _ completed))
  · obtain ⟨tE, hrun, hdone⟩ := memSet2_fault_entryV2 hW ha64 h scope store memory noHalves width quantity little v
      faults
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **write (`Mem_set`)**: the single store call obligation. -/
theorem memSet_runOK2V2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScopeV2 u va acc c) (store : Mem.Store.StoreAccV2 acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set va n acc v u = .ok () t → t.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc v u) := by
  rw [Mem_set.eq_def] at htags ⊢
  exact memSet2_runOK2V2 hW ha64 hB h scope store memory noHalves width quantity little _ ram htags

end

end IsaWitness.Std.Cycle.Proof
