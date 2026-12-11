module
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run

/-! # Straddling crossing reads: the first byte faults (plan item 3.6)

A misaligned read crossing a 16-byte quantity runs byte by byte, lowest address first. When the translation of the
first byte (`va` itself) can only fault, the read takes the data abort at that byte and no other byte is translated,
so nothing is assumed about the other bytes' configurations. A read straddling VA bit 55 is such a read (the first
byte is out of the lower range, or in the upper range under `E0PD1`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public section

private theorem memRead2_lane0Fault {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (_scope : IsaWitness.Std.Translate.InScope s va acc c) (_data : DataLoadAcc acc)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (Stable : State → Prop) (initial : Stable s)
    (stableFrame : ∀ a b, Frame a b → Stable a → Stable b)
    (lane0 : ∀ (aligned : Bool) (t : State), t.regs = s.regs → Stable t →
      ∃ final, AArch64_MemSingle_read va 1 acc aligned t = .error (.User (.Error_ExceptionTaken ())) final ∧
        terminal final) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc pair false) s (fun _ _ => False) := by
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, misaligned, Bool.not_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
      (fun _ _ frame => frame))) fun seed u next => ?_
  have prefixFrame := frame.trans next
  simp only [ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (guard u prefixFrame)) fun guard cut hguard => ?_
  obtain ⟨rfl, afterGuard⟩ := hguard
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have beforeQuantity := prefixFrame.trans afterGuard
  have lseOn : HaveLSE2Ext () cut = .ok true cut := by
    rw [HaveLSE2Ext, feature_run, beforeQuantity.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl | rfl | rfl <;> rfl
  have quantityFalse : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false := by
    unfold inQuantity16 at crosses
    simpa using crosses
  have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) cut =
      .ok false cut := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ cut = .ok () cut by rw [n16]; rfl)]
    rw [quantityFalse]
    rfl
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, cut, query, rfl, rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      cut (fun b u => b = false ∧ u = cut))) fun b after h => ?_
  obtain ⟨rfl, stateEq⟩ := h
  subst after
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1642)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ u f1 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1643)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ w f2 => ?_
  have ready := beforeQuantity.trans (f1.trans f2)
  have lrcpc : HaveLRCPC3Ext () w = .ok (featureAt w.regs .FEAT_LRCPC3) w := by
    rw [HaveLRCPC3Ext, feature_run]
  have highFirst : (do
      let _ ← HaveLRCPC3Ext ()
      pure false : SailM Bool) w = .ok false w := by
    rw [bind_okS lrcpc]
    rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, w, highFirst, rfl, rfl⟩ : Runs (do
      let _ ← HaveLRCPC3Ext (); pure false) w
      (fun b u => b = false ∧ u = w))) fun b out hb => ?_
  obtain ⟨rfl, outEq⟩ := hb
  subst out
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨final, fault, terminalAt⟩ := lane0 false w ready.1 (stableFrame s w ready initial)
  try rw [bind_assoc]
  exact normalOrTakenWith_bind (P := fun _ _ => False) (Or.inr ⟨final, fault, terminalAt⟩) (fun _ _ h => h.elim)

/-- The first byte's walk only faults: the crossing read takes the data abort there. -/
private theorem memRead2DataByteCross_lane0V {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc pair false) s (fun _ _ => False) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  refine memRead2_lane0Fault (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    (fun t frame => unalignedFaultsL_run scope data notOrdered memory frame.1) width pair misaligned crosses noHalves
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

end

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof.S3StraddleRead
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Straddle read call obligation (`read`, single).** A misaligned plain data load crossing a 16-byte quantity
whose first byte's walk only faults takes the data abort into `ReadAbortDone W sX`. -/
theorem memRead_lane0_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : Mem.Store.DataLoadAcc acc) (memory : Mem.Store.MemPremises u)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (n : Int) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl <;> rfl
  rcases Translate.Proof.memRead2DataByteCross_lane0V hW ha64 h scope faults noHalves data memory notOrdered width false
    (by simpa only [Bool.false_eq_true, ite_false] using misaligned) crosses with ⟨_, _, _, hfalse⟩ | ⟨tE, taken, hdone⟩
  · exact hfalse.elim
  · have hrun : Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, Functor.map, EStateM.map, taken, bind,
        EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **Straddle read call obligation (`readP`).** As `memRead_lane0_runOK2`, for `Mem_read__1`. -/
theorem memReadP_lane0_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : Mem.Store.DataLoadAcc acc) (memory : Mem.Store.MemPremises u)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl <;> rfl
  rcases Translate.Proof.memRead2DataByteCross_lane0V hW ha64 h scope faults noHalves data memory notOrdered width pair
    misaligned crosses with ⟨_, _, _, hfalse⟩ | ⟨tE, taken, hdone⟩
  · exact hfalse.elim
  · have hrun : Mem_read__1 va n acc pair u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, Functor.map, EStateM.map, taken, bind,
        EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end

end IsaWitness.Std.Cycle.Proof.S3StraddleRead
