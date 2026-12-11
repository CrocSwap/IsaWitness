/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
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
# S3: ordered data reads with walk-value agreement, tag-free

The ordered data read obligation of `S3ReadOrderedData` (now retired; ordered GPR or ASIMD reads, any alignment, outside the 16-byte ASIMD
two-halves branch) with the two corrections already made for the plain crossing reads (`S3ReadCrossValue`):
the crossing lanes' backing is assumed only at memories reached from the call memory by the lanes' own walk updates
(`WalkUpdated`), so it can hold for completed walks; and the tag premises are dropped, since `ReadPost` carries the
tags (decision 12). Suffix `V`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- `ordRead_cross_mem` for a GPR or ASIMD access outside the two-halves branch. -/
private theorem ordReadD_cross_memV {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : DataLoadAcc acc)
    (memory : MemPremises s) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (n : Int) = false) (crosses : ¬ inQuantity16 va n)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      WalkUpdated c acc va n s.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem ∧
        WalkUpdated c acc va n s.mem t.mem) := by
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    guard width false (by simpa only [Bool.false_eq_true, ite_false] using misaligned) crosses noHalves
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

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The read call obligation for an ordered GPR or ASIMD read, any alignment, tag-free, with walk-value
agreement.** As the retired tagged obligation of `S3ReadOrderedData`, without the tag premises (tags come from `ReadPost`, decision 12) and
with each crossing lane's backing assumed only at memories reached from `u.mem` by the lanes' own walk updates
(`WalkUpdated`). -/
theorem memRead_orderedData_runOK2V {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (dataAcc : Mem.Store.DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (whole : Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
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
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hread : Mem_read va n acc u = (Sail.BitVec.castWidth <$> Mem_read__2 va n acc false false) u := by
    simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordAlignmentD_run (n := n) c scope frame
    memory notGcs dataAcc.plain.1 dataAcc.plain.2.1 dataAcc.plain.2.2 ordered
    (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have taken_ok : ∀ tE, Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE →
      ReadAbortDone W sX tE →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
    intro tE hrun hdone
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩
  cases fault : Translate.Proof.orderedAlignmentFault u va n
  · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
    by_cases qty : Mem.Store.inQuantity16 va n
    · rcases Translate.Proof.ordReadD_quantity_mem hW ha64 h scope dataAcc noHalves memory width qty ordered little
        good (whole qty) with ⟨v, t, run2, w, post⟩ | ⟨tE, taken, hdone⟩
      · have hrun : Mem_read va n acc u = .ok v t := by
          rw [hread]; simp only [Functor.map, EStateM.map, run2, Sail.BitVec.castWidth_eq]
        rw [hrun]
        exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
      · exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone
    · obtain ⟨nonByte, misaligned⟩ := Translate.Proof.orderedCross_width width qty
      rcases Translate.Proof.ordReadD_cross_memV hW ha64 h scope (lanes qty) noHalves dataAcc memory ordered nonByte
        misaligned qty (fun t frame => by simpa only [misaligned, Bool.not_false, ite_true] using good t frame)
        (bytes qty) with ⟨v, t, run2, _, hfin, _⟩ | ⟨tE, taken, hdone⟩
      · have hrun : Mem_read va n acc u = .ok v t := by
          rw [hread]; simp only [Functor.map, EStateM.map, run2, Sail.BitVec.castWidth_eq]
        rw [hrun]
        exact (runOK2_ok _ _).2 hfin
      · exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone
  · obtain ⟨tE, taken, hdone⟩ := Translate.Proof.ordMemRead2_alignmentFault_mem hW ha64 false false
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
      scope.plain.2.2.2.1 notIfetch h
    exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone


end


end IsaWitness.Std.Cycle.Proof
