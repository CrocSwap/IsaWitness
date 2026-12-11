/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3 write side: a plain store crossing a 16-byte quantity, byte by byte

A misaligned plain data store (`Mem_set__2 … pair false`, 2 to 16 bytes, single or pair) that crosses a 16-byte
quantity runs as `n` one-byte stores. At a call state `u` of the instruction started at `sX` it either completes
keeping `ExecInvW W sX`, or takes a data abort into `ReadAbortDone W sX`.

**Memory-aware copies.** The private `UserView.DecodeEL0.MemoryCrossTerminal` chain hands its abort continuation
only the abort state's registers, and its between-lane predicate (`Stable`) sees only memory, not tags. The two
lemmas below are copies: `storeChunk_mem` (of `storeChunk_normal_or_fault_with_terminal`, abort continuation
`readAbort_entry` at the lane's start state) and `memSet2_byteCross_of_guard_state` (of
`memSet2_byteCross_of_guard_with_terminal`, with `Stable` on states, kept by frames and draw-counter bumps).
They are kept local because changing `MemoryCrossTerminal` in place rebuilds 114 modules (owner's decision).

Tags: each byte store keeps tags by its `StorePost` (S1 amendment, signed by Doug 2026-12-10: `StorePost` carries `s'.tags = s.tags`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem storeChunk_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) {t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope t va acc c) (store : StoreAcc acc)
    (aligned : Bool) (value : BitVec 8)
    (lse : featureAt t.regs .FEAT_LSE2 = true) (mte : featureAt t.regs .FEAT_MTE2 = false)
    (ram : ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56)
    (h : Cycle.Proof.ExecInvW W sX t) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_set va 1 acc aligned value) t
      (fun _ u => StorePost t (translate c (memOf t) (accessOf acc aligned) va) c.ee 1
        (Sail.BitVec.castWidth value) u) := by
  have data : (accessOf acc aligned).fetch = false := by unfold accessOf; rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  have quantity : inQuantity16 va 1 := inQuantity16_of (by omega) (by omega)
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  unfold AArch64_MemSingle_set
  dsimp only
  rcases dataTranslation_cases c (memOf t) (accessOf acc aligned) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      obtain ⟨ordinary, bound⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, fun i hi => by rw [show i = 0 by omega, Nat.add_zero]; exact ordinary, bound⟩
    exact normalOrTakenWith_of_run (by simpa only [Sail.BitVec.castWidth_eq] using (
      storeSingle_run aligned value scope store lse mte (.inl rfl) quantity chunks))
  · exact Or.inr (memSingleSet_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) t va 1 acc aligned false value (.inl rfl) quantity
      lse mte (translateData_fault_taken_mem scope store.gpr aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

private theorem memSet2_byteCross_of_guard_state {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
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
    (stableBump : ∀ (k : Nat) a, Stable a → Stable (bumpState k a))
    (lane : ∀ i < n, ∀ (aligned : Bool) (value : BitVec 8) (t : State), t.regs = s.regs →
      Stable t →
      NormalOrTakenWith terminal (AArch64_MemSingle_set (va + BitVec.ofNat 64 i) 1 acc aligned value) t
        (fun _ u => u.regs = s.regs ∧ Stable u)) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc pair false v) s (fun _ t => t.regs = s.regs ∧ Stable t) := by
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
  have first := lane 0 (by omega) false (Sail.BitVec.extractLsb v 7 0) ready readyFrame.1
    (stableFrame _ _ readyFrame initial)
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTakenWith_bind first fun _ u memoryPost => ?_
  obtain ⟨regs, stable⟩ := memoryPost
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨_, bumpState 1195 u, devPage, rfl, rfl⟩ :
      Runs (ConstrainUnpredictable .Unpredictable_DEVPAGE2) u
        (fun choice t => choice = (if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else Constraint.Constraint_NONE) ∧
          t = bumpState 1195 u))) fun _ after determined => ?_
  obtain ⟨rfl, same⟩ := determined
  subst after
  have allowed : ArmFull.assert
      (((if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else Constraint.Constraint_NONE) == Constraint.Constraint_FAULT) ||
        ((if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else Constraint.Constraint_NONE) == Constraint.Constraint_NONE))
      "sail-inputs/03-v8_base.sail:28329.63-28329.64" (bumpState 1195 u) = .ok () (bumpState 1195 u) := by
    split <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.ofOk (P := fun _ t => t = bumpState 1195 u) allowed rfl)) fun _ state same => ?_
  subst state
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
    (normalOrTakenWith_forIn 1 (n - 1) _ (fun _ (_ : Unit) t => t.regs = s.regs ∧ Stable t)
      ?_ () (bumpState 1195 u) ⟨regs, stableBump 1195 u stable⟩ ?_) fun _ final after => ?_
  · intro i lower upper _ state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTakenWith_bind (lane i (by omega) _ _ state post.1 post.2) fun _ endState effect => ?_
    exact Or.inl ⟨_, _, rfl, (), rfl, effect⟩
  · simp [RangeFold.boundsFrom]
    omega
  · exact Or.inl ⟨(), final, rfl, after⟩

/-- **The crossing byte-by-byte store, as `NormalOrTakenWith`.** -/
private theorem memSet2DataByteCross_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc pair false value) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) := by
  have notFetch : ∀ al, (accessOf acc al).fetch = false := by
    intro al
    unfold accessOf
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  have isWrite : ∀ al, (accessOf acc al).write = true := fun _ => store.write
  have raw := memSet2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope store.be memory
    (fun t frame => unalignedFaults_run scope store memory frame.1) noHalves value width
    pair misaligned crosses little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) ⟨h, fun _ _ => rfl, fun _ => id⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag byte t regs ⟨hT, stable⟩
    have here := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have result := storeChunk_mem hW ha64 here store flag byte
      (by rw [regs]; exact memory.lse2) (by rw [regs]; exact memory.noMTE2)
      (fun alt member pa attrs ng gp outcome => by
        obtain ⟨ordinary, bound, _⟩ := ram i hi flag t regs stable alt member pa attrs ng gp outcome
        exact ⟨ordinary, bound⟩) hT
    rcases result with ⟨⟨⟩, final, completed, post⟩ | fault
    · have hF : Cycle.Proof.ExecInvW W sX final :=
        Cycle.Proof.execInvW_storePost hB hT here.cfg (notFetch flag) (isWrite flag)
          (by
            intro _ _ pa _ _ _ _ k hk
            obtain rfl : k = 0 := by omega
            rfl)
          post (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
      have future j (hj : j < n) := storeDataPost_scopeFrame store.gpr flag (Sail.BitVec.castWidth byte) post
        (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa attrs ng gp outcome a found byte index k hk
          have zero : byte = 0 := by omega
          simpa only [zero, Nat.add_zero] using
            (ram i hi flag t regs stable alt member pa attrs ng gp outcome).2.2 j hj a
              (by rw [← stable.1 j hj]; exact found) k hk)
      have ⟨sameRegs, _, present⟩ := future i hi
      refine Or.inl ⟨(), final, completed, sameRegs.trans regs, hF, ?_, ?_⟩
      · intro j hj
        exact ((future j hj).2.1).trans (stable.1 j hj)
      · exact fun a initial => present a (stable.2 a initial)
    · exact Or.inr fault
  exact raw

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

end


end IsaWitness.Std.Cycle.Proof
