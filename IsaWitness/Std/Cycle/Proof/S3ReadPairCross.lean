/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle

/-!
# Gap 4 .readP, decision 113 P4a/P4b: the pair read at a half-aligned address crossing a 16-byte quantity

`Mem_read__2 va n acc true false` with `IsAligned(va, n/2)` and the bytes outside one 16-byte quantity (LDP W at
12 mod 16, LDP X at 8 mod 16, LDP S at 12 mod 16) skips the alignment gate and runs two half reads, each inside its
quantity. `read2_alignedPairCross_post` is a local copy of PairTerminal's private two-half combinator, with a final
post (for `ExecInvW`) and the GPR premise replaced by the model's own split test `noHalves` (decision 113 P4b: any
data access type outside the AdvSIMD 16-byte split). `memReadPPairCross_runOK2_of_args` is the RunOK2 obligation
on `S3MemPremises.PairCrossReadArgs`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem read2_alignedPairCross_post {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable Post : State → Prop)
    (first : ∀ t, Frame s t → NormalOrTakenWith terminal (AArch64_MemSingle_read va (readHalf n) acc true) t
      (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal (AArch64_MemSingle_read (BitVec.addInt va (readHalf n)) (readHalf n) acc true) t
        (fun _ u => u.regs = s.regs ∧ Post u)) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc true false) s
      (fun _ t => ∃ mid, Post mid ∧ Frame mid t) := by
  have modelAligned := readAlignment (va := va) (n := n) (pair := true) (aligned := true)
    (by omega) (fun _ => width) aligned
  change IsAligned__1 va (readHalf n : Int) = true at modelAligned
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [data.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  have quantityFalse :
      (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false := by
    unfold inQuantity16 at crosses
    simpa using crosses
  unfold Mem_read__2
  dsimp only
  simp only [modelAligned, noHalves, Bool.false_eq_true, Bool.not_true, ite_false, ite_true, pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ f => f))) fun _ t f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _ u f2 => ?_
  have pref := f1.trans f2
  have lseOn : HaveLSE2Ext () u = .ok true u := by
    rw [HaveLSE2Ext, feature_run, pref.1, memory.lse2]
  have short : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl <;> rfl
  have tested : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) u =
      .ok false u := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ u = .ok () u by rw [short]; rfl)]
    rw [quantityFalse]
    rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, u, tested, rfl, rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      u (fun b next => b = false ∧ next = u))) fun _ next testedPost => ?_
  obtain ⟨rfl, same⟩ := testedPost
  subst next
  simp only [Bool.false_eq_true, ite_false, Bool.true_and, ite_true]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := u) (P := fun _ t => t = u)
    (by rcases width with rfl | rfl <;> rfl) rfl)) fun _ before same => ?_
  subst before
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1644)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ v f3 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1645)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ begin f4 => ?_
  have ready := pref.trans (f3.trans f4)
  have lrcpc : HaveLRCPC3Ext () begin = .ok (featureAt begin.regs .FEAT_LRCPC3) begin := by
    rw [HaveLRCPC3Ext, feature_run]
  have lowFirst : (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) begin = .ok false begin := by
    rw [bind_okS lrcpc]
    rfl
  simp only [Bool.and_false]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, begin, lowFirst, rfl, rfl⟩ : Runs (do let _ ← HaveLRCPC3Ext (); pure false)
      begin (fun high t => high = false ∧ t = begin))) fun _ before low => ?_
  obtain ⟨rfl, same⟩ := low
  subst before
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTakenWith_bind (P := fun _ t => t.regs = s.regs ∧ Post t) ?_ fun _ after finalPost => ?_
  · refine normalOrTakenWith_bind (P := fun _ t => t.regs = s.regs ∧ Post t) ?_ fun _ finish sameRegs => ?_
    · refine normalOrTakenWith_bind (normalOrTakenWith_map _ (first begin ready)) fun low midway lowPost => ?_
      obtain ⟨_, _, midRegs, stable⟩ := lowPost
      refine normalOrTakenWith_bind (normalOrTakenWith_map _ (second midway midRegs stable)) fun high finish highPost => ?_
      obtain ⟨_, _, sameRegs, post⟩ := highPost
      exact Or.inl ⟨(high, low), finish, rfl, sameRegs, post⟩
    · exact Or.inl ⟨_, _, rfl, sameRegs⟩
  obtain ⟨finalRegs, post⟩ := finalPost
  rw [data.be]
  have bigEndian := LdstKit.bigEndian_run after
    (by rw [finalRegs]; exact scope.execEL0) (by rw [finalRegs]; exact scope.aarch64)
    (by rw [finalRegs]; exact scope.noA32) (by rw [finalRegs]; exact scope.aa64el0)
  have be : LdstKit.bigEnd after.regs = false := by rw [finalRegs]; exact hbe
  rw [be] at bigEndian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.bigEndState after, bigEndian, rfl, rfl⟩ : Runs (BigEndian .AccessType_GPR)
      after (fun big t => big = false ∧ t = LdstKit.bigEndState after))) fun big finish result => ?_
  obtain ⟨rfl, rfl⟩ := result
  exact Or.inl ⟨_, _, rfl, after, post, frame_bigEndState after⟩


/-- One half of the pair read: an in-quantity chunk of any data access type at a call state of the instruction
started at `sX`; completes with its `ReadPost`, or takes the data abort into `ReadAbortDone W sX`
(`S3ReadSimd.simdHalfRead_mem` for any data access type and width, through `AArch64_MemSingle_read`). -/
private theorem dataHalfRead_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {m : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (width : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16) (quantity : inQuantity16 va m)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < m, isMMIO (pa + i) = false) ∧ pa + m ≤ 2 ^ 56 ∧
          ReadBacked m pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read va m acc true) s
      (fun _ u => ∃ low, ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee m low u) := by
  have noFetch : (accessOf acc true).fetch = false := by
    unfold accessOf; rcases data.data with k | k <;> rw [k] <;> rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with k | k <;> rw [k] <;> rfl
  have inner : NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va m acc true false) s
      (ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee m) := by
    rcases dataTranslation_cases c (memOf s) (accessOf acc true) va noFetch with
      ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
    · refine normalOrTakenWith_of_run (readSingleChunk_run true false scope data memory width
        (fun hp => by cases hp) quantity ?_ (fun _ => rfl))
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      obtain ⟨ordinary, bound, bytes⟩ :=
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, ordinary, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
    · exact Or.inr (memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va m acc true false
        width quantity memory.lse2 memory.noMTE2
        (translateData_fault_taken_mem scope data.data true faults
          (Cycle.Proof.readAbort_entry hW ha64 h true scope notIfetch)))
  rcases inner with ⟨val, u, completed, post⟩ | ⟨u, fault, ended⟩
  · exact Or.inl ⟨Sail.BitVec.castWidth val, u,
      by simp only [AArch64_MemSingle_read, Functor.map, EStateM.map, completed], val, post⟩
  · exact Or.inr ⟨u, by simp only [AArch64_MemSingle_read, Functor.map, EStateM.map, fault], ended⟩
/-- **The pair aligned-half crossing read, as `NormalOrTakenWith`**, ending in `ExecInvW W sX`: each half is one
in-quantity chunk read (`memSingleRead_dataChunk_normal_or_fault_with_terminal`, data abort into `ReadAbortDone`),
the completed half keeping `ExecInvW` (`execInvW_readPostNT`). -/
private theorem memRead2PairCross_memNT {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
          ReadBacked (readHalf n) pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
              ReadBacked (readHalf n) pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc true false) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have raw := read2_alignedPairCross_post (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory width
    aligned crosses noHalves little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ low, ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t)
    (fun t => Cycle.Proof.ExecInvW W sX t) ?_ ?_
  case refine_1 =>
    intro t frame
    have translated := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have hT : Cycle.Proof.ExecInvW W sX t := Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
    have runHalf := dataHalfRead_mem hW ha64 hT translated data (premises frame.1) halfWidth firstQuantity
      (by rw [sameMem]; intro alt member pa attrs ng gp outcome
          obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt member pa attrs ng gp outcome
          refine ⟨ordinary, wrap, ?_⟩
          unfold ReadBacked at bytes ⊢
          simpa only [frame.2.1] using bytes)
    rcases runHalf with ⟨val, u, completed, low, post⟩ | fault
    · have hU : Cycle.Proof.ExecInvW W sX u := Cycle.Proof.execInvW_readPostNT hT translated.cfg post
      rw [sameMem] at post
      have same : u.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
        exact regs
      exact Or.inl ⟨val, u, completed, same.trans frame.1, hU, low, ReadPost.before frame post⟩
    · exact Or.inr fault
  case refine_2 =>
    intro t regs ⟨hT, low, post⟩
    obtain ⟨here, backing⟩ := secondBacking low t post
    have runHalf := dataHalfRead_mem hW ha64 hT here data (premises regs) halfWidth secondQuantity backing
    rcases runHalf with ⟨val, u, completed, low2, post2⟩ | fault
    · have same : u.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post2
        exact r
      exact Or.inl ⟨val, u, completed, same.trans regs, Cycle.Proof.execInvW_readPostNT hT here.cfg post2⟩
    · exact Or.inr fault
  rcases raw with ⟨val, t, completed, mid, hMid, frame⟩ | fault
  · exact Or.inl ⟨val, t, completed, Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 hMid⟩
  · exact Or.inr fault

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false

public section

/-- **The pair aligned-half crossing read call obligation** (decision 113 P4a/P4b). At a call state `u`
(`ExecInvW W sX u`), `Mem_read__1 va n acc true` on `PairCrossReadArgs` either completes keeping `ExecInvW W sX` or
takes a data abort into `ReadAbortDone W sX`. -/
theorem memReadPPairCross_runOK2_of_args {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (hP : PairCrossReadArgs u va n acc c) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc true u) := by
  unfold PairCrossReadArgs at hP
  obtain ⟨scope, data, memory, width, aligned, crosses, noHalves, little, first, second⟩ := hP
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl <;> rfl
  rcases Translate.Proof.memRead2PairCross_memNT hW ha64 h scope data memory width aligned crosses noHalves
    little first second with ⟨value, final, completed, hfin⟩ | ⟨tE, taken, hdone⟩
  · have hrun : Mem_read__1 va n acc true u = .ok (Sail.BitVec.castWidth value) final := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_ok _ _).2 hfin
  · have hrun : Mem_read__1 va n acc true u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, taken, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end

end IsaWitness.Std.Cycle.Proof
