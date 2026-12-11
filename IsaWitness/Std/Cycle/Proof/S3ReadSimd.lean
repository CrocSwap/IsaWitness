/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
public import IsaWitness.Std.Cycle.Proof.S3StoreSimd
import all IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3: the 16-byte AdvSIMD read in two halves at a call state (statement S of `S3ReadExclSimdStmt`)

A 16-byte AdvSIMD read at an 8-byte boundary (`Mem_read__2 va 16 acc pair false`, reached from `Mem_read va 16 acc`
and `Mem_read__1 va 16 acc pair`) runs as two 8-byte half reads. As for the SIMD store (`S3StoreSimd`): the
`SimdHalvesTerminal` two-half read combinator with its final post generalized and its `unordered` premise replaced by
`orderedAligned` (`read2_simdHalves_post`: a local copy of the private
`SimdHalvesTerminal.read2_simdHalves_normal_or_taken_with_terminal`, kept local so that file does not change). Each
half goes through `simdHalfRead_mem`: `readSingleChunk_run` (its `ReadPost`; an ordered half needs the aligned flag),
or a translation fault into `ReadAbortDone W sX` (`readAbort_entry` at the half's start state). A completed half keeps
`ExecInvW W sX` by `execInvW_readPost`; each half read's tags are a premise (`halfTags`) at the state that half
starts from.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem normalOrTakenWith_map' {terminal : State → Prop} {α β : Type} (f : α → β) {m : SailM α} {s : State}
    {P : α → State → Prop} (read : NormalOrTakenWith terminal m s P) :
    NormalOrTakenWith terminal (f <$> m) s (fun b t => ∃ a, b = f a ∧ P a t) := by
  rcases read with ⟨a, t, completed, h⟩ | ⟨t, fault, ended⟩
  · exact Or.inl ⟨f a, t, by simp only [Functor.map, EStateM.map, completed], a, rfl, h⟩
  · exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, fault], ended⟩

/-- The two-half read combinator with a general final post (copy of the private
`read2_simdHalves_normal_or_taken_with_terminal`, ordered accesses allowed when aligned). -/
private theorem read2_simdHalves_post {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (pair : Bool) (eightAligned : va.toNat % 8 = 0)
    (simd : acc.acctype = .AccessType_ASIMD) (little : runVal (BigEndian acc.acctype) s = some false)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if pair then 8 else 16) = true)
    (Stable : State → Prop) (Post : State → Prop)
    (first : ∀ t, Frame s t →
      NormalOrTakenWith terminal (AArch64_MemSingle_read__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair) t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal (AArch64_MemSingle_read__1 (BitVec.addInt va 8) 8 acc
        (IsAligned__1 va (if pair then 8 else 16)) pair) t (fun _ u => u.regs = s.regs ∧ Post u)) :
    NormalOrTakenWith terminal (Mem_read__2 va 16 acc pair false) s
      (fun _ t => ∃ mid, Post mid ∧ Frame mid t) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have h8 : IsAligned__1 va 8 = true := isAligned1_of va 8 (by decide) eightAligned
  have two : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) = true := by
    rw [simd, h8]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [data.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_read__2
  dsimp only
  simp only [two, ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ f => f))) fun _ t f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := 16 * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((16 : Int) * 8))))) (fun _ _ f => f))) fun _ u f2 => ?_
  have beforeGate := f1.trans f2
  have gate : Runs (if !aligned then AArch64_UnalignedAccessFaults acc va 16 else pure false)
      u (fun flag next => flag = false ∧ Frame u next) :=
    readAlignGate scope data memory beforeGate.1 (aligned := aligned) (n := 16) orderedAligned
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run gate) fun guard before result => ?_
  obtain ⟨rfl, frame⟩ := result
  simp only [Bool.false_eq_true, ite_false]
  have ready := beforeGate.trans frame
  refine normalOrTakenWith_bind (P := fun _ t => t.regs = s.regs ∧ Post t) ?_ fun _ after finalPost => ?_
  · refine normalOrTakenWith_bind (normalOrTakenWith_map' _ (first before ready)) fun low midway lowPost => ?_
    obtain ⟨_, _, midRegs, stable⟩ := lowPost
    refine normalOrTakenWith_bind (normalOrTakenWith_map' _ (second midway midRegs stable))
      fun high finish highPost => ?_
    obtain ⟨_, _, sameRegs, post⟩ := highPost
    exact Or.inl ⟨_, _, rfl, sameRegs, post⟩
  obtain ⟨finalRegs, post⟩ := finalPost
  rw [data.be]
  have endian := LdstKit.bigEndian_run after
    (by rw [finalRegs]; exact scope.execEL0) (by rw [finalRegs]; exact scope.aarch64)
    (by rw [finalRegs]; exact scope.noA32) (by rw [finalRegs]; exact scope.aa64el0)
  have be : LdstKit.bigEnd after.regs = false := by rw [finalRegs]; exact hbe
  rw [be] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.bigEndState after, endian, rfl, rfl⟩ : Runs (BigEndian .AccessType_GPR)
      after (fun big t => big = false ∧ t = LdstKit.bigEndState after))) fun big finish result => ?_
  obtain ⟨rfl, rfl⟩ := result
  exact Or.inl ⟨_, _, rfl, after, post, frame_bigEndState after⟩

/-- An 8-byte AdvSIMD half read at a call state `s` of the instruction started at `sX`: completes with its
`ReadPost`, or takes the data abort into `ReadAbortDone W sX`. -/
private theorem simdHalfRead_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool) (quantity : inQuantity16 va 8)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va 8 acc aligned pair) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine normalOrTakenWith_of_run (readSingleChunk_run aligned pair scope data memory width
      (fun _ => Or.inl rfl) quantity ?_ orderedAligned)
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ordinary, bound, bytes⟩ :=
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ordinary, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact Or.inr (memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va 8 acc aligned pair
      width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data.data aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

/-- **The two-half AdvSIMD read, as `NormalOrTakenWith`**, ending in `ExecInvW W sX` up to a frame. -/
private theorem memRead2SimdHalves_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if pair then 8 else 16) = true)
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (halfTags : (∀ (v : BitVec (8 * 8)) (t t' : State), Frame s t →
      AArch64_MemSingle_read__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair t = .ok v t' →
        t'.tags = t.tags) ∧
      (∀ (low v : BitVec (8 * 8)) (t t' : State),
        ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
        AArch64_MemSingle_read__1 (BitVec.addInt va 8) 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair t =
          .ok v t' → t'.tags = t.tags)) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va 16 acc pair false) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have raw := read2_simdHalves_post (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory pair
    eightAligned simd little orderedAligned
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ low, ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t)
    (fun t => Cycle.Proof.ExecInvW W sX t)
    (by
      intro t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
      have hT : Cycle.Proof.ExecInvW W sX t :=
        Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
      rcases simdHalfRead_mem hW ha64 hT here data (simdHalf_memPremises scope memory frame.1)
        simd aligned pair firstQuantity orderedAligned
        (by rw [sameMem]; intro alt member pa attrs ng gp outcome
            obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt member pa attrs ng gp outcome
            exact ⟨ordinary, wrap, by unfold ReadBacked at bytes ⊢; simpa only [frame.2.1] using bytes⟩) with
        ⟨val, u, completed, post⟩ | fault
      · have hU : Cycle.Proof.ExecInvW W sX u :=
          Cycle.Proof.execInvW_readPost hT here.cfg post
            (halfTags.1 _ _ _ frame completed)
        rw [sameMem] at post
        have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post; exact regs
        exact Or.inl ⟨val, u, completed, same.trans frame.1, hU, val, ReadPost.before frame post⟩
      · exact Or.inr fault)
    (by
      intro t regs ⟨hT, low, post⟩
      have post1 := post
      obtain ⟨here, backing⟩ := secondBacking low t post
      rcases simdHalfRead_mem hW ha64 hT here data (simdHalf_memPremises scope memory regs)
        simd aligned pair secondQuantity orderedAligned backing with ⟨val, u, completed, post2⟩ | fault
      · have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post2; exact r
        exact Or.inl ⟨val, u, completed, same.trans regs,
          Cycle.Proof.execInvW_readPost hT here.cfg post2 (halfTags.2 low _ _ _ post1 completed)⟩
      · exact Or.inr fault)
  rcases raw with ⟨val, t, completed, mid, hMid, frame⟩ | fault
  · exact Or.inl ⟨val, t, completed, Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 hMid⟩
  · exact Or.inr fault

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

end


end IsaWitness.Std.Cycle.Proof
