/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
# S3: ordered data reads, GPR or ASIMD, at any alignment

`S3ReadOrderedMis.memRead_orderedAny_runOK2` covers ordered GPR reads. The ordered SIMD loads (`LDAPUR` SIMD&FP,
FEAT_LRCPC3) use an `AccessType_ASIMD` descriptor with `acqpc` set. The model's ordered alignment check uses the access
type only to rule out GCS, so here the GPR premise becomes `DataLoadAcc` (GPR or ASIMD), and the byte order step uses
the general `bigEndian_run'`.

A 16-byte ASIMD access at an 8-aligned address takes the model's two-halves branch. `noHalves` excludes it; that case is
the open R5 item.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- `unalignedLse2_run` with "not GCS" in place of "GPR". -/
private theorem ordUnalignedD_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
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
      have afterFrame : Frame s after :=
        frame.trans ((frame_skip _ _).trans (IsaWitness.Std.Mem.Store.frame_bump _ _))
      refine Runs.bind ⟨sctlr0 t.regs, after, query, ?_⟩
      simp only [frame.1]
      cases check : _get_SCTLRType_nAA (sctlr0 s.regs) == 0#1
      · exact Runs.pure ⟨rfl, afterFrame⟩
      · exact Runs.bind ⟨inQuantity16Flag va n, after, quantity16_run va n bound after, Runs.pure ⟨rfl, afterFrame⟩⟩
  · simp only [ite_true]
    refine Runs.bind ⟨true, t, lse, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
    exact Runs.bind ⟨inQuantity16Flag va n, t, quantity16_run va n bound t, Runs.pure ⟨rfl, frame⟩⟩

/-- `orderedAlignment_run` for a GPR or ASIMD access. -/
private theorem ordAlignmentD_run {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (c : Cfg) (scope : InScope s va acc c) (current : Frame s t) (memory : MemPremises s)
    (notGcs : (acc.acctype == .AccessType_GCS) = false) (exclusive : acc.exclusive = false)
    (atomic : acc.atomicop = false) (noRcw : acc.rcw = false) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (bound : n ≤ 16) :
    Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = orderedAlignmentFault s va n ∧ Frame t u) := by
  cases aligned : IsAligned__1 va n
  · have prem : MemPremises t :=
      ⟨current.1 ▸ memory.lse2, current.1 ▸ memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) current.1).trans memory.noAlignCheck⟩
    have guard := ordUnalignedD_run (s := t) (va := va) (current.1.symm ▸ scope.execEL0)
      (current.1.symm ▸ scope.noA32) (current.1.symm ▸ scope.aa64el0) prem notGcs noRcw scope.plain.2.2.2.1 bound
    simp only [aligned, Bool.not_false, ite_true, orderedAlignmentFault, Bool.true_and]
    refine guard.mono fun b u ⟨result, frame⟩ => ⟨?_, frame⟩
    simp only [exclusive, atomic, Bool.false_or, Bool.false_eq_true, ite_false, ordered, Bool.true_and,
      current.1] at result
    cases naa : _get_SCTLRType_nAA (LdstKit.sctlr0 s.regs) == 0#1 <;> simpa only [naa, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ite_false, ite_true] using result
  · simp only [orderedAlignmentFault, aligned, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact Runs.pure ⟨rfl, Frame.refl t⟩

/-- `ordRead_quantity_mem` for a GPR or ASIMD access outside the two-halves branch. -/
private theorem ordReadD_quantity_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (memory : MemPremises s) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s
      (fun _ t => ∃ v : BitVec (n * 8),
        ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va) c.ee n v t) := by
  let aligned := IsAligned__1 va n
  have notNV : (acc.acctype == .AccessType_NV2) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have pre : LdstKit.BigEnd.bigEndPre s.regs := ⟨scope.execEL0, scope.aarch64, scope.noA32, scope.aa64el0⟩
  have le : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    rw [LdstKit.BigEnd.bigEndian_run' _ notNV s pre] at little
    exact Option.some.inj little
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641) (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
      (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _ u second => ?_
  have initial := frame.trans second
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u initial)) fun _ before result => ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have ready := initial.trans checked
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨true, before,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ before (fun v t => v = true ∧ t = before)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf before = memOf s := by unfold memOf; rw [ready.2.1]
  have chunk := ordReadChunk_mem hW ha64 (Cycle.Proof.execInvW_same ready.1 ready.2.1 ready.2.2.2.2.2.2 h)
    currentScope data (orderedMemPremises scope memory ready.1) aligned quantity width ordered
    (by rw [sameMem]; intro alt member pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt member pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault, ended⟩
  · rw [sameMem] at post
    have post0 := ReadPost.before ready post
    have same : done.regs = s.regs := by
      obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post0
      exact same
    have endian : BigEndian acc.acctype done = .ok false (LdstKit.BigEnd.bigEndState done) := by
      rw [LdstKit.BigEnd.bigEndian_run' _ notNV done (by rw [same]; exact pre), same, le]
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.BigEnd.bigEndState done, ?_, v, ReadPost.after post0 (frame_bigEndState done)⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault], ended⟩

/-- `ordRead_cross_mem` for a GPR or ASIMD access outside the two-halves branch. -/
private theorem ordReadD_cross_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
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
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (laneTags : ∀ i < n, ∀ (aligned : Bool) (t t' : State) (v : BitVec (1 * 8)), t.regs = s.regs →
      AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned t = .ok v t' → t'.tags = t.tags) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) := by
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    guard width false (by simpa only [Bool.false_eq_true, ite_false] using misaligned) crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) ⟨h, fun _ _ => rfl, fun _ => id⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag t regs ⟨hT, stable⟩
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    rcases ordReadChunk_mem hW ha64 hT current data currentMem flag quantity (.inl rfl) ordered
      (backing i hi flag t regs stable) with ⟨value, after, completed, post⟩ | ⟨after, fault, ended⟩
    · have hrun : AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc flag t = .ok value after := by
        unfold AArch64_MemSingle_read
        simp only [Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
      have hF : Cycle.Proof.ExecInvW W sX after :=
        Cycle.Proof.execInvW_readPost hT current.cfg post (laneTags i hi flag t after value regs hrun)
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, hrun, sameRegs.trans regs, hF, ?_, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
    · exact Or.inr ⟨after, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], ended⟩
  exact raw

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

end


end IsaWitness.Std.Cycle.Proof
