/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
public import IsaWitness.Std.Cycle.Proof.S3ReadSimd
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal

/-!
# Gap 4, decision 106 b1: the ordered 16-byte AdvSIMD read at 8 mod 16

`Mem_read__2` runs its alignment gate on the full 16 bytes before the AdvSIMD two-half split. For an ordered access at
8 mod 16 the LSE2 quantity test fails, so the gate's flag is `SCTLR.nAA = 0`:

* `nAA = 0`: alignment data abort (`ordMemRead2_alignmentFault_mem`);
* `nAA = 1`: the two-half split, each 8-byte half in its quantity and read through the misaligned-ordered chunk read
  (`ordReadChunk_mem` with ReadBacked backing).

Local copies, kept here so their files do not change: `unalignedLse2_runD` (`unalignedLse2_run` for any non-GCS
access type), `read2_simdHalves_postG` (`read2_simdHalves_post` with the gate a premise), `memRead2SimdMid_memNT`
(`memRead2SimdHalves_memNT` with ordered halves), `ordReadChunk_memP` (`ordReadChunk_mem` with ReadBacked backing).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem unalignedLse2_runD {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (memory : MemPremises s)
    (notGcs : (acc.acctype == .AccessType_GCS) = false) (noRcw : acc.rcw = false) (noLs64 : acc.ls64 = false)
    (bound : n ≤ 16) :
    Runs (AArch64_UnalignedAccessFaults acc va n) s
      (fun b t => b = (if acc.exclusive || acc.atomicop then !inQuantity16Flag va n
        else if (acc.acqsc || acc.acqpc || acc.relsc) && (_get_SCTLRType_nAA (sctlr0 s.regs) == 0#1)
        then !inQuantity16Flag va n else false) ∧ Frame s t) := by
  unfold AArch64_UnalignedAccessFaults
  refine Runs.bind (runs_of_runVal (alignmentEnforced_det s el0) memory.noAlignCheck rfl fun t frame => ?_)
  simp only [Bool.false_eq_true, ite_false, notGcs, noRcw, noLs64]
  have lse : HaveLSE2Ext () t = .ok true t := by
    rw [HaveLSE2Ext, feature_run, frame.1, memory.lse2]
  cases exclusiveOrAtomic : acc.exclusive || acc.atomicop
  · simp only [Bool.false_eq_true, ite_false]
    cases ordered : (acc.acqsc || acc.acqpc || acc.relsc)
    · exact Runs.pure ⟨rfl, frame⟩
    · simp only [ite_true]
      refine Runs.bind ⟨true, t, lse, ?_⟩
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
      let after := bumpState 667 (skipState (regime0Sites t.regs) t)
      have query := sctlr1_run t (frame.1.symm ▸ el0) (frame.1.symm ▸ no32) (frame.1.symm ▸ aa64)
      have afterFrame : Frame s after := frame.trans ((frame_skip _ _).trans (IsaWitness.Std.Mem.Store.frame_bump _ _))
      refine Runs.bind ⟨sctlr0 t.regs, after, query, ?_⟩
      simp only [frame.1]
      cases check : _get_SCTLRType_nAA (sctlr0 s.regs) == 0#1
      · exact Runs.pure ⟨rfl, afterFrame⟩
      · exact Runs.bind ⟨inQuantity16Flag va n, after, quantity16_run va n bound after, Runs.pure ⟨rfl, afterFrame⟩⟩
  · simp only [ite_true]
    refine Runs.bind ⟨true, t, lse, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
    exact Runs.bind ⟨inQuantity16Flag va n, t, quantity16_run va n bound t, Runs.pure ⟨rfl, frame⟩⟩


/-- The alignment gate of an ordered 16-byte read at 8 mod 16: the quantity test fails, so the gate's flag is
`SCTLR.nAA = 0` (fault) / `nAA = 1` (no fault). -/
private theorem midGate {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s) (frame : Frame s t)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true) (mid : va.toNat % 16 = 8) :
    Runs (if !IsAligned__1 va (16 : Int) then AArch64_UnalignedAccessFaults acc va 16 else pure false) t
      (fun b u => b = (_get_SCTLRType_nAA (sctlr0 s.regs) == 0#1) ∧ Frame t u) := by
  have mis : IsAligned__1 va (16 : Int) = false :=
    isAligned1_false va 16 (by simp) (by unfold isAligned; simp; omega)
  have notQ : inQuantity16Flag va 16 = false := by
    cases h : inQuantity16Flag va 16
    · rfl
    · have := inQuantity16_toNat ((inQuantity16Flag_iff va 16).1 h) (by omega) (by omega)
      omega
  have prem : MemPremises t :=
    ⟨frame.1 ▸ memory.lse2, frame.1 ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) frame.1).trans memory.noAlignCheck⟩
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases data.data with h | h <;> rw [h] <;> rfl
  have guard := unalignedLse2_runD (s := t) (va := va) (n := 16) (frame.1.symm ▸ scope.execEL0)
    (frame.1.symm ▸ scope.noA32) (frame.1.symm ▸ scope.aa64el0) prem notGcs data.plain.2.2 scope.plain.2.2.2.1
    (by omega)
  simp only [mis, Bool.not_false, ite_true]
  refine guard.mono fun b u ⟨result, fr⟩ => ⟨?_, fr⟩
  simp only [data.plain.1, data.plain.2.1, Bool.false_or, Bool.false_eq_true, ite_false, ordered, Bool.true_and,
    frame.1, notQ, Bool.not_false] at result
  cases naa : _get_SCTLRType_nAA (sctlr0 s.regs) == 0#1 <;> simp_all

private theorem ordReadChunk_memP {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) := by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine ordReadChunkOk_mem hW ha64 h aligned scope data.data memory width quantity ?_ (ordAll ordered)
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ram, bound, bytes⟩ := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ram, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact .inr (memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va n acc aligned false
      width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data.data aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

/-- The two-half read combinator with a general final post (copy of the private
`read2_simdHalves_normal_or_taken_with_terminal`, the alignment gate a premise). -/
private theorem read2_simdHalves_postG {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (pair : Bool) (eightAligned : va.toNat % 8 = 0)
    (simd : acc.acctype = .AccessType_ASIMD) (little : runVal (BigEndian acc.acctype) s = some false)
    (gateOK : ∀ u, Frame s u → Runs (if !IsAligned__1 va (if pair then 8 else 16)
      then AArch64_UnalignedAccessFaults acc va 16 else pure false) u (fun b v => b = false ∧ Frame u v))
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
    gateOK u beforeGate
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

/-- **The two-half AdvSIMD read of an ordered access off its 16-byte alignment, as `NormalOrTakenWith`**, ending in `ExecInvW W sX` up to a frame. -/
private theorem memRead2SimdMid_memNT {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (gateOK : ∀ u, Frame s u → Runs (if !IsAligned__1 va (if false then 8 else 16)
      then AArch64_UnalignedAccessFaults acc va 16 else pure false) u (fun b v => b = false ∧ Frame u v))
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if false then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if false then 8 else 16))) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if false then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va 16 acc false false) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  let aligned := IsAligned__1 va (if false then 8 else 16)
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have raw := read2_simdHalves_postG (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory false
    eightAligned simd little gateOK
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ low, ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t)
    (fun t => Cycle.Proof.ExecInvW W sX t)
    (by
      intro t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
      have hT : Cycle.Proof.ExecInvW W sX t :=
        Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
      rcases ordReadChunk_memP hW ha64 hT here data (simdHalf_memPremises scope memory frame.1)
        aligned firstQuantity (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ordered
        (by rw [sameMem]; intro alt member pa attrs ng gp outcome
            obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt member pa attrs ng gp outcome
            exact ⟨ordinary, wrap, by unfold ReadBacked at bytes ⊢; simpa only [frame.2.1] using bytes⟩) with
        ⟨val, u, completed, post⟩ | fault
      · have hU : Cycle.Proof.ExecInvW W sX u :=
          Cycle.Proof.execInvW_readPostNT hT here.cfg post
        rw [sameMem] at post
        have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post; exact regs
        exact Or.inl ⟨val, u, completed, same.trans frame.1, hU, val, ReadPost.before frame post⟩
      · exact Or.inr fault)
    (by
      intro t regs ⟨hT, low, post⟩
      have post1 := post
      obtain ⟨here, backing⟩ := secondBacking low t post
      rcases ordReadChunk_memP hW ha64 hT here data (simdHalf_memPremises scope memory regs)
        aligned secondQuantity (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ordered backing with ⟨val, u, completed, post2⟩ | fault
      · have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post2; exact r
        exact Or.inl ⟨val, u, completed, same.trans regs,
          Cycle.Proof.execInvW_readPostNT hT here.cfg post2⟩
      · exact Or.inr fault)
  rcases raw with ⟨val, t, completed, mid, hMid, frame⟩ | fault
  · exact Or.inl ⟨val, t, completed, Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 hMid⟩
  · exact Or.inr fault

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false

public section

/-- **Decision 106 b1: the ordered 16-byte AdvSIMD read at 8 mod 16** (`Mem_read va 16 acc`). The model's
alignment gate runs before the two-half split: with `SCTLR.nAA = 0` the quantity test fails and the read takes an
alignment data abort into `ReadAbortDone W sX`; with `nAA = 1` it runs as two ordered 8-byte half reads (each in
its quantity, each through the misaligned-ordered chunk read), completing with `ExecInvW W sX` or taking a data
abort. -/
theorem memReadSimdMid_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (data : Mem.Store.DataLoadAcc acc) (simd : acc.acctype = .AccessType_ASIMD) (memory : Mem.Store.MemPremises u)
    (mid : va.toNat % 16 = 8) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (firstBacking : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if false then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          Kit.Closure.UserOnly.ReadBacked 8 pa {u with mem := Translate.applyUpdate c.ee u.mem alt.update})
    (secondBacking : ∀ low t,
      Mem.Store.ReadPost u (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va (if false then 8 else 16))) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va (if false then 8 else 16))) (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              Kit.Closure.UserOnly.ReadBacked 8 pa {t with mem := Translate.applyUpdate c.ee t.mem alt.update}) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va 16 acc u) := by
  have sizeOK : ((16 : Nat) == 1 || (16 : Nat) == 2 || (16 : Nat) == 4 || (16 : Nat) == 8 || (16 : Nat) == 16) = true :=
    rfl
  have eightAligned : va.toNat % 8 = 0 := by omega
  cases naa : _get_SCTLRType_nAA (LdstKit.sctlr0 u.regs) == 0#1
  · have gateOK : ∀ t, Translate.Proof.Frame u t → Translate.Proof.Runs (if !IsAligned__1 va (if false then 8 else 16)
        then AArch64_UnalignedAccessFaults acc va 16 else pure false) t (fun b v => b = false ∧ Translate.Proof.Frame t v) :=
      fun t fr => (Translate.Proof.midGate scope data memory fr ordered mid).mono
        fun b v ⟨hb, hv⟩ => ⟨hb.trans naa, hv⟩
    rcases Translate.Proof.memRead2SimdMid_memNT hW ha64 h scope data memory eightAligned simd little
      ordered gateOK firstBacking secondBacking with ⟨value, final, completed, hfin⟩ | ⟨tE, taken, hdone⟩
    · have hrun : Mem_read va 16 acc u = .ok (Sail.BitVec.castWidth value) final := by
        simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
          Functor.map, EStateM.map, completed]
      rw [hrun]
      exact (runOK2_ok _ _).2 hfin
    · have hrun : Mem_read va 16 acc u = .error (.User (.Error_ExceptionTaken ())) tE := by
        simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
          Functor.map, EStateM.map, taken]
      rw [hrun]
      exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
        by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩
  · have guard : Translate.Proof.alignmentAbortGuard u va 16 acc false := fun t fr => by
      have g := Translate.Proof.midGate scope data memory fr ordered mid
      simp only [Bool.false_eq_true, ite_false]
      exact g.mono fun b v ⟨hb, hv⟩ => ⟨hb.trans naa, hv⟩
    have noIf : (acc.acctype == .AccessType_IFETCH) = false := by rw [simd]; rfl
    obtain ⟨tE, taken, hdone⟩ := Translate.Proof.ordMemRead2_alignmentFault_mem hW ha64 false false guard
      scope.plain.2.2.2.1 noIf h
    have hrun : Mem_read va 16 acc u = .error (.User (.Error_ExceptionTaken ())) tE := by
      simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, taken]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩


/-- **b1 call obligation on `S3MemPremises.SimdMidReadArgs`** (MemReadPremise disjunct 6). -/
theorem memReadSimdMid_runOK2_of_args {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Translate.Cfg} (hP : SimdMidReadArgs u va acc c) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va 16 acc u) := by
  unfold SimdMidReadArgs at hP
  obtain ⟨mid, ordered, scope, data, simd, memory, little, first, second⟩ := hP
  exact memReadSimdMid_runOK2 hW ha64 h scope data simd memory mid ordered little first second

end

end IsaWitness.Std.Cycle.Proof
