/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ReadFrameEC
public import IsaWitness.Std.Cycle.Proof.DataAbortEC
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
public import IsaWitness.Std.Cycle.Proof.ReadECBase
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StraddleRead
import all IsaWitness.Std.Cycle.Proof.S3GapReadSimdMid
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Cycle.Proof.ReadECCross
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 1600000
public section

theorem readSimdOrdered_ec {x s : State} (h : ExecW x s)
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
    ReadFrameEC s va 16 acc := by
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by rw [simd]; rfl
  let aligned := IsAligned__1 va (if false then 8 else 16)
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have raw := read2_simdHalves_postG (terminal := fun t => ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24)
    scope data memory false eightAligned simd little gateOK
    (fun t => ∃ low, ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t)
    (fun t => t.regs = s.regs)
    (by
      intro t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
      rcases orderedReadChunk_normal_or_fault_with_terminal here data (simdHalf_memPremises scope memory frame.1)
        aligned firstQuantity (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ordered
        (by rw [sameMem]; intro alt hm pa attrs ng gp outcome
            obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt hm pa attrs ng gp outcome
            exact ⟨ordinary, wrap, by unfold ReadBacked at bytes ⊢; simpa only [frame.2.1] using bytes⟩)
        (fun z eq => abort_ec_terminal h nf z (eq.trans frame.1)) with
        ⟨val, u, completed, post⟩ | fault
      · rw [sameMem] at post
        have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post; exact regs
        exact Or.inl ⟨val, u, completed, same.trans frame.1, val, ReadPost.before frame post⟩
      · exact Or.inr fault)
    (by
      intro t regs st
      obtain ⟨low,post⟩ := st
      obtain ⟨here, backing⟩ := secondBacking low t post
      rcases orderedReadChunk_normal_or_fault_with_terminal here data (simdHalf_memPremises scope memory regs)
        aligned secondQuantity (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ordered backing
        (fun z eq => abort_ec_terminal h nf z (eq.trans regs)) with ⟨val,u,ok,p⟩ | fault
      · obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := p
        exact .inl ⟨val,u,ok,eq.trans regs,eq.trans regs⟩
      · exact .inr fault)
  refine readEC_of_inner (post := fun _ t => ∃ z : State, z.regs = s.regs ∧ Frame z t)
    (by decide) raw ?_
  rintro _ _ ⟨z,eq,fr⟩
  exact fr.1.trans eq

theorem readSimd_ec {x s : State} (h : ExecW x s) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (args : SimdReadArgs s va acc c false) :
    ReadFrameEC s va 16 acc := by
  obtain ⟨sc,data,simd,mem,eight,le,al,first,second⟩ := args
  cases ord : (acc.acqsc || acc.acqpc || acc.relsc)
  · exact readEC_of_inner (post := fun _ t => t.regs = s.regs) (by decide)
      (memRead2_simdHalves_normal_or_fault_regs_with_terminal sc data mem false eight simd le ord
        first second (abort_ec_terminal h (by rw [simd]; rfl))) (fun _ _ p => p)
  · refine readSimdOrdered_ec h sc data mem eight simd le ord ?_ first second
    intro t fr
    have good : IsAligned__1 va 16 = true := al ord
    simp only [good, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ⟨false,t,rfl,rfl,Frame.refl _⟩

theorem readSimdMid_ec {x s : State} (h : ExecW x s) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (args : SimdMidReadArgs s va acc c) :
    ReadFrameEC s va 16 acc := by
  obtain ⟨mid,ord,sc,data,simd,mem,le,first,second⟩ := args
  cases naa : _get_SCTLRType_nAA (LdstKit.sctlr0 s.regs) == 0#1
  · exact readSimdOrdered_ec h sc data mem (by omega) simd le ord
      (fun t fr => (midGate sc data mem fr ord mid).mono fun b v p => ⟨p.1.trans naa,p.2⟩) first second
  · refine .inr (readAlign_ec h (by rw [simd]; rfl) (by decide) ?_ sc.plain.2.2.2.1)
    intro t fr
    simp only [Bool.false_eq_true,ite_false]
    exact (midGate sc data mem fr ord mid).mono fun b v p => ⟨p.1.trans naa,p.2⟩

end
end IsaWitness.Std.Translate.Proof
