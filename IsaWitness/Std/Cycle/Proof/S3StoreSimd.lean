/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3 write side: the 16-byte AdvSIMD store in two halves

A 16-byte AdvSIMD store at an 8-byte boundary (`Mem_set__2 va 16 acc pair false`) runs as two 8-byte half stores.
As for the crossing pair (`S3StoreCross`): the `SimdHalvesTerminal` two-half combinator with its final post
generalized (`set2_simdHalves_post`: a copy of the private
`SimdHalvesTerminal.set2_simdHalves_normal_or_taken_with_terminal`, kept local because changing that file in place
rebuilds 106 GB10 chip modules), each half through `storeSimdHalf_mem` (abort continuation
`readAbort_entry` at the half's start state; a completed half keeps `ExecInvW W sX` by `execInvW_pairPost`).
Each half store keeps tags by its `PairPost` (S1 amendment, signed by Doug 2026-12-10).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem set2_simdHalves_post {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (pair : Bool) (eightAligned : va.toNat % 8 = 0)
    (simd : acc.acctype = .AccessType_ASIMD) (little : runVal (BigEndian acc.acctype) s = some false)
    (v : BitVec 128) (Stable : State → Prop) (Post : State → Prop)
    (first : ∀ (value : BitVec 64) t, Frame s t →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair value) t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ (value : BitVec 64) t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 (BitVec.addInt va 8) 8 acc
        (IsAligned__1 va (if pair then 8 else 16)) pair value) t (fun _ t => Post t)) :
    NormalOrTakenWith terminal (Mem_set__2 va 16 acc pair false v) s (fun _ t => Post t) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have h8 : IsAligned__1 va 8 = true := isAligned1_of va 8 (by decide) eightAligned
  have two : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) = true := by
    rw [simd, h8]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [two, ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have init := frame.trans draw
  have gate : Runs (if !aligned then AArch64_UnalignedAccessFaults acc va 16 else pure false)
      u (fun flag next => flag = false ∧ Frame u next) := by
    cases align : aligned
    · exact unalignedFaults_run scope store memory init.1
    · exact Runs.pure ⟨rfl, Frame.refl u⟩
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run gate) fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false]
  have checked := init.trans alignFrame
  rw [store.be]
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
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := atStore)
    (P := fun _ t => t = atStore) (by rfl) rfl)) fun _ state same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1652) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1653) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  refine normalOrTakenWith_bind (first _ ready readyFrame) fun _ middle firstPost => ?_
  exact second _ middle firstPost.1 firstPost.2

/-- An 8-byte SIMD half store at a call state `t` of the instruction started at `sX`: completes with its pair
post, or takes the data abort into `ReadAbortDone W sX`. -/
private theorem storeSimdHalf_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool) (value : BitVec 64)
    (pairAligned : pair = true → aligned = true) (quantity : inQuantity16 va 8)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_set__1 va 8 acc aligned pair value) s
      (fun _ t => PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 value t) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have good : ∀ selected ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases pair
    · refine normalOrTakenWith_of_run ((storeSingle_run (n := 8) aligned value scope store memory.lse2
        memory.noMTE2 width quantity good).mono ?_)
      intro _ t post
      obtain ⟨selected, member, p, a, ng, gp, ran, regs, mem, _, _, other⟩ := post
      exact ⟨selected, member, p, a, ng, gp, ran, regs, mem, other⟩
    · have h : aligned = true := pairAligned rfl
      subst aligned
      exact normalOrTakenWith_of_run (storePair_run (n := 8) value scope store memory.lse2 memory.noMTE2
        (.inl rfl) quantity good)
  · exact Or.inr (memSingleSet_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va 8 acc aligned pair
      value width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope store.gpr aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

/-- **The two-half SIMD store, as `NormalOrTakenWith`.** -/
private theorem memSet2SimdHalves_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      PairPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va 16 acc pair false value) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have pairAligned : pair = true → aligned = true := by
    intro hp
    subst pair
    exact isAligned1_of va 8 (by decide) eightAligned
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have isWrite : (accessOf acc aligned).write = true := store.write
  have width8 : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  exact set2_simdHalves_post scope store memory pair eightAligned simd little value
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ low, PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t)
    (fun t => Cycle.Proof.ExecInvW W sX t)
    (by
      intro low t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
      have hT : Cycle.Proof.ExecInvW W sX t :=
        Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
      rcases storeSimdHalf_mem hW ha64 hT here store (simdHalf_memPremises scope memory frame.1)
        simd aligned pair low pairAligned firstQuantity (by rw [sameMem]; exact firstRam) with
        ⟨⟨⟩, u, completed, post⟩ | fault
      · have hU : Cycle.Proof.ExecInvW W sX u :=
          Cycle.Proof.execInvW_pairPost hB hT here.cfg noFetch isWrite
            (Cycle.Proof.storePage_of_quantity width8 firstQuantity) post
              (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
        rw [sameMem] at post
        obtain ⟨alt, member, pa, attrs, ng, gp, ok, regs, mem, choice, cycle, output, ptags⟩ := post
        exact Or.inl ⟨(), u, completed, regs.trans frame.1, hU, low, alt, member, pa, attrs, ng, gp,
          ok, regs.trans frame.1, mem.trans (by rw [frame.2.1]), choice.trans frame.2.2.2.1,
          cycle.trans frame.2.2.2.2.1, output.trans frame.2.2.2.2.2.1,
          ptags.trans frame.2.2.2.2.2.2⟩
      · exact Or.inr fault)
    (by
      intro high t regs ⟨hT, low, post⟩
      obtain ⟨here, ram⟩ := secondRam low t post
      rcases storeSimdHalf_mem hW ha64 hT here store (simdHalf_memPremises scope memory regs)
        simd aligned pair high pairAligned secondQuantity ram with ⟨⟨⟩, u, completed, post2⟩ | fault
      · exact Or.inl ⟨(), u, completed,
          Cycle.Proof.execInvW_pairPost hB hT here.cfg noFetch isWrite
            (Cycle.Proof.storePage_of_quantity width8 secondQuantity) post2
              (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post2; exact ht)⟩
      · exact Or.inr fault)

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The 16-byte AdvSIMD two-half store call obligation.** At a call state `u` (`ExecInvW W sX u`), a 16-byte
AdvSIMD store at an 8-byte boundary (`Mem_set__2 va 16 acc pair false`) either completes keeping `ExecInvW W sX`
or takes a data abort into `ReadAbortDone W sX`. Each half store keeps tags by its `PairPost`. -/
theorem memSet2SimdHalves_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u) (pair : Bool)
    (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      Mem.Store.PairPost u (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va 16 acc pair false value u) := by
  rcases Translate.Proof.memSet2SimdHalves_mem hW ha64 hB h scope store memory pair eightAligned simd little value
    firstRam secondRam with ⟨⟨⟩, final, completed, hfin⟩ | ⟨tE, taken, hdone⟩
  · rw [completed]
    exact (runOK2_ok _ _).2 hfin
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end


end IsaWitness.Std.Cycle.Proof
