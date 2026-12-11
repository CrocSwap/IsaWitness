/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3 read side: a plain load crossing a 16-byte quantity, byte by byte

A misaligned plain data load (`Mem_read__2 … pair false`, 2 to 16 bytes, single or pair) that crosses a 16-byte
quantity runs as `n` one-byte reads. At a call state `u` of the instruction started at `sX` it either completes
keeping `ExecInvW W sX`, or takes a data abort into `ReadAbortDone W sX`.

**Memory-aware copies.** The private `UserView.DecodeEL0.MemoryCrossTerminal` read chain hands its abort
continuation only the abort state's registers, and its between-lane predicate sees only registers and memory, not
tags. The two private lemmas below are copies: `readChunk_mem` (of `memSingleRead_dataChunk_normal_or_fault_with_terminal`,
abort continuation `readAbort_entry` at the lane's start state) and `memRead2_byteCross_of_guard_state` (of
`memRead2_byteCross_of_guard_with_terminal`, with `Stable` on states, kept by frames and draw-counter bumps). They
are local because changing `MemoryCrossTerminal` in place rebuilds 114 modules.

Tags: each byte read's tags are a premise (`laneTags`), the same placeholder as the store side, pending the
`StorePost`/`ReadPost` amendment.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem readChunk_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope t va acc c) (data : DataLoadAcc acc) (aligned : Bool) (memory : MemPremises t)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
        ReadBacked 1 pa { t with mem := applyUpdate c.ee t.mem alt.update })
    (h : Cycle.Proof.ExecInvW W sX t) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read va 1 acc aligned) t
      (ReadPost t (translate c (memOf t) (accessOf acc aligned) va) c.ee 1) := by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have width : (1 : Nat) = 1 ∨ (1 : Nat) = 2 ∨ (1 : Nat) = 4 ∨ (1 : Nat) = 8 ∨ (1 : Nat) = 16 := Or.inl rfl
  have quantity : inQuantity16 va 1 := inQuantity16_of_aligned (Or.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
  rcases dataTranslation_cases c (memOf t) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunk : ∀ selected ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ i < 1, ((applyUpdate c.ee t.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      have covers := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, covers.1, covers.2.1,
        fun i hi => Option.isSome_iff_exists.mpr (covers.2.2 i hi)⟩
    refine Or.inl ?_
    unfold AArch64_MemSingle_read
    exact runs_map ((readSingleChunk_run aligned false scope data memory width
      (fun bad => False.elim (Bool.false_ne_true bad)) quantity chunk ordered).mono
      fun _ _ actual => ReadPost.cast actual)
  · obtain ⟨final, fault, terminalAt⟩ := memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX)
      t va 1 acc aligned false width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data.data aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch))
    exact Or.inr ⟨final, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], terminalAt⟩

private theorem memRead2_byteCross_of_guard_state {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (scope : IsaWitness.Std.Translate.InScope s va acc c) (data : DataLoadAcc acc)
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
    (stableBump : ∀ (k : Nat) a, Stable a → Stable (bumpState k a))
    (lane : ∀ i < n, ∀ (aligned : Bool) (t : State), t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun _ u => u.regs = s.regs ∧ Stable u)) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Stable t) := by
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
  have first := lane 0 (by omega) false w ready.1 (stableFrame s w ready initial)
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTakenWith_bind first fun byte u hu => ?_
  obtain ⟨regs, valid⟩ := hu
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, bumpState 1195 u, devPage, rfl, rfl⟩ :
      Runs (ConstrainUnpredictable .Unpredictable_DEVPAGE2) u
        (fun choice t => choice = (if Sail.Int.toNatChecked draw == 0 then .Constraint_FAULT else .Constraint_NONE) ∧
          t = bumpState 1195 u))) fun choice after post => ?_
  obtain ⟨rfl, same⟩ := post
  subst after
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (P := fun _ t => t = bumpState 1195 u) (by split <;> rfl) rfl)) fun _ after same => ?_
  subst after
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
    (normalOrTakenWith_forIn 1 (n - 1) _ (fun i (_ : BitVec (n * 8)) t => t.regs = s.regs ∧ Stable t)
      ?_ _ (bumpState 1195 u) ⟨regs, stableBump 1195 u valid⟩ ?_) fun value final after => ?_
  · intro i lower upper bytes state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTakenWith_bind (lane i (by omega) _ state post.1 post.2) fun next endState effect => ?_
    exact Or.inl ⟨_, _, rfl, _, rfl, effect⟩
  · rw [Int.toNatChecked_of_nonneg _ (by omega)]
    simp [RangeFold.boundsFrom]
    omega
  · rw [data.be]
    simp only [pure_bind]
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run
      (⟨_, _, LdstKit.bigEndian_run final (by rw [after.1]; exact scope.execEL0)
        (by rw [after.1]; exact scope.aarch64) (by rw [after.1]; exact scope.noA32)
        (by rw [after.1]; exact scope.aa64el0), rfl⟩ :
      Runs (BigEndian .AccessType_GPR) final (fun _ t => t = LdstKit.bigEndState final))) fun _ endState same => ?_
    subst endState
    have frame := frame_bigEndState final
    exact Or.inl ⟨_, _, rfl, frame.1.trans after.1, stableFrame final _ frame after.2⟩

/-- **The crossing byte-by-byte load, as `NormalOrTakenWith`.** -/
private theorem memRead2DataByteCross_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (laneTags : ∀ i < n, ∀ (aligned : Bool) (t t' : State) (v : BitVec (1 * 8)), t.regs = s.regs →
      AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned t = .ok v t' → t'.tags = t.tags) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) := by
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    (fun t frame => unalignedFaultsL_run scope data notOrdered memory frame.1) width pair misaligned crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) ⟨h, fun _ _ => rfl, fun _ => id⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag t regs ⟨hT, stable⟩
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    rcases readChunk_mem hW ha64 current data flag currentMem (fun on => by rw [notOrdered] at on; cases on)
      (backing i hi flag t regs stable) hT with ⟨value, after, completed, post⟩ | fault
    · have hF : Cycle.Proof.ExecInvW W sX after :=
        Cycle.Proof.execInvW_readPost hT current.cfg post (laneTags i hi flag t after value regs completed)
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, completed, sameRegs.trans regs, hF, ?_, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
    · exact Or.inr fault
  exact raw

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

end


end IsaWitness.Std.Cycle.Proof
