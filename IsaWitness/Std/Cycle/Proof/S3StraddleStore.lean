module
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-! # Straddling crossing stores: the first byte faults (plan item 3.6)

A misaligned store crossing a 16-byte quantity runs byte by byte, lowest address first. When the translation of the
first byte (`va` itself) can only fault, the store takes the data abort at that byte and no other byte is translated
or written, so nothing is assumed about the other bytes' configurations. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem memSet2_lane0Fault {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (dataEndian : BigEndian acc.acctype = BigEndian .AccessType_GPR)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (v : BitVec (n * 8))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (unaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : State → Prop) (initial : Stable s)
    (stableFrame : ∀ a b, Frame a b → Stable a → Stable b)
    (lane0 : ∀ (aligned : Bool) (value : BitVec 8) (t : State), t.regs = s.regs → Stable t →
      ∃ final, AArch64_MemSingle_set va 1 acc aligned value t = .error (.User (.Error_ExceptionTaken ())) final ∧
        terminal final) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc pair false v) s (fun _ _ => False) := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [dataEndian] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves, unaligned, Bool.not_false, ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have init := frame.trans draw
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u init))
    fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have checked := init.trans alignFrame
  rw [dataEndian]
  have endian := LdstKit.bigEndian_run before
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd before.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.bigEndState before, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) before (fun big t => big = false ∧ t = LdstKit.bigEndState before)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl <;> rfl
  have quantityFalse : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false := by
    unfold inQuantity16 at crosses
    simpa using crosses
  have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool)
      atStore = .ok false atStore := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ atStore = .ok () atStore by rw [n16]; rfl)]
    rw [quantityFalse]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, atStore, query, rfl, rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      atStore (fun quantity state => quantity = false ∧ state = atStore))) fun _ state tested => ?_
  obtain ⟨rfl, rfl⟩ := tested
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  have sizeOk : ArmFull.assert (n >b 1) "sail-inputs/03-v8_base.sail:28314.23-28314.24" atStore =
      .ok () atStore := by rcases width with rfl | rfl | rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.ofOk (P := fun _ t => t = atStore) sizeOk rfl)) fun _ state same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1648) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1649) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  have lrcpc : HaveLRCPC3Ext () ready = .ok (featureAt ready.regs .FEAT_LRCPC3) ready := by
    rw [HaveLRCPC3Ext, feature_run]
  have highFirst : (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) ready = .ok false ready := by
    rw [bind_okS lrcpc]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, ready, highFirst, rfl, rfl⟩ : Runs
      (do let _ ← HaveLRCPC3Ext (); pure false) ready
      (fun high state => high = false ∧ state = ready))) fun _ state determined => ?_
  obtain ⟨rfl, same⟩ := determined
  subst state
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨final, fault, terminalAt⟩ := lane0 false (Sail.BitVec.extractLsb v 7 0) ready readyFrame.1
    (stableFrame _ _ readyFrame initial)
  try rw [bind_assoc]
  first
    | exact normalOrTakenWith_bind (P := fun _ _ => False) (Or.inr ⟨final, fault, terminalAt⟩) (fun _ _ h => h.elim)
    | (simp only [BitVec.add_zero]
       try rw [bind_assoc]
       exact normalOrTakenWith_bind (P := fun _ _ => False) (Or.inr ⟨final, fault, terminalAt⟩) (fun _ _ h => h.elim))

/-- The first byte's walk only faults: the crossing store takes the data abort there. -/
private theorem memSet2DataByteCross_lane0 {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc pair false value) s
      (fun _ _ => False) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  refine memSet2_lane0Fault (terminal := Cycle.Proof.ReadAbortDone W sX) scope store.be memory
    (fun t frame => unalignedFaults_run scope store memory frame.1) noHalves value width pair misaligned crosses little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ t.mem = s.mem) ⟨h, rfl⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, fr.2.1.trans st.2⟩) ?_
  intro aligned byte t regs ⟨hT, hm⟩
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  have current : InScope t va acc c := inScope_transport scope regs (by rw [hmem]) (fun x hx => by rw [hm]; exact hx)
  have quantity : inQuantity16 va 1 := inQuantity16_of (by omega) (by omega)
  exact memSingleSet_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) t va 1 acc aligned false byte
    (.inl rfl) quantity (by rw [regs]; exact memory.lse2) (by rw [regs]; exact memory.noMTE2)
    (translateData_fault_taken_mem current store.gpr aligned (faults _ aligned)
      (Cycle.Proof.readAbort_entry hW ha64 hT aligned current notIfetch))

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof.S3StraddleStore
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Straddle store call obligation (`Mem_set__2`).** A misaligned plain data store crossing a 16-byte quantity
whose first byte's walk only faults takes the data abort at that byte, into `ReadAbortDone W sX`. -/
theorem memSet2_lane0_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc pair false value u) := by
  rcases Translate.Proof.memSet2DataByteCross_lane0 hW ha64 h scope faults store memory noHalves value width pair
    misaligned crosses little with ⟨_, _, _, hfalse⟩ | ⟨tE, taken, hdone⟩
  · exact hfalse.elim
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **Straddle store call obligation (`Mem_set`)**: the plain byte-crossing store, pair = false. -/
theorem memSet_lane0_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (n : Int) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc value u) := by
  unfold Mem_set
  exact memSet2_lane0_runOK2 hW ha64 h scope faults store memory noHalves _ width false misaligned crosses little

end

end IsaWitness.Std.Cycle.Proof.S3StraddleStore
