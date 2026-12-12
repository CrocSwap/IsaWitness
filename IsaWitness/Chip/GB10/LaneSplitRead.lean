/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchWord

import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Chip.GB10.LaneSplitScope
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 230000

private theorem width8 : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private theorem plainSimd : (simd.acqsc || simd.acqpc || simd.relsc) = false := by decide +kernel

-- CORE: the low lane is in backed RAM and its walk makes no descriptor update.
private theorem lowRead : ∃ v t, Mem_read 0xff8#64 8 simd s1 = .ok v t ∧
    t.regs = s1.regs ∧ t.mem = s1.mem := by
  have ready : ∀ a ∈ (translate c1 (memOf s1) (accessOf simd true) 0xff8#64).alts,
      ∃ pa attrs ng gp, a.outcome = .ok pa attrs ng gp ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧
        pa + 8 ≤ 2^56 ∧ ∀ i < 8, ((applyUpdate c1.ee s1.mem a.update).get? (pa + i)).isSome := by
    intro a ha
    obtain ⟨⟨attrs,ng,gp,ok⟩,hu⟩ := firstOK ha
    refine ⟨0x20ff8,attrs,ng,gp,ok,?_,by decide,?_⟩
    · intro i hi
      rw [show 0x20ff8 + i = 0x20000 + (0xff8 + i) by omega]
      exact pageReg (0xff8 + i) (Nat.add_lt_add_left hi 0xff8)
    · rw [hu]
      intro i hi
      rw [show 0x20ff8 + i = 0x20000 + (0xff8 + i) by omega]
      exact pageHas (0xff8 + i) (Nat.add_lt_add_left hi 0xff8)
  obtain ⟨v,t,completed,post⟩ := memRead2_quantitySingle_run false firstScope
    (rdData .AccessType_ASIMD false (.inr rfl)) MappedRW.memPremises width8
    (by unfold inQuantity16; decide +kernel) rfl (rdLittle .AccessType_ASIMD false false (.inr rfl))
    (fun o => by rw [plainSimd] at o; cases o) (by rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel]; exact ready)
  obtain ⟨a,ha,_,_,_,_,_,regs,mem,_⟩ := post
  rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel] at ha
  rw [(firstOK ha).2] at mem
  refine ⟨v,t,?_,regs,mem⟩
  unfold Mem_read
  simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
    PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]

private theorem highRead : ∃ u, Mem_read 0x1000#64 8 simd s1 = .error (.User (.Error_ExceptionTaken ())) u ∧
    ReadAbortDone [] s1 u :=
  memRead_fault_entry witFp s1_nRW s1_inv nextScope rfl width8
    (rdData .AccessType_ASIMD false (.inr rfl)) plainSimd
    (by unfold inQuantity16; decide +kernel) MappedRW.memPremises (by
      rw [show IsAligned__1 0x1000#64 (8 : Nat) = true by decide +kernel]; exact nextFault)

public theorem readSat : ∃ (s : State) (acc : AccessDescriptor), ∃ v t u,
    acc.acctype = .AccessType_ASIMD ∧ Mem_read 0xff8#64 8 acc s = .ok v t ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧
    Mem_read 0x1000#64 8 acc s = .error (.User (.Error_ExceptionTaken ())) u ∧ ReadAbortDone [] s u := by
  obtain ⟨v,t,hrun,regs,mem⟩ := lowRead
  obtain ⟨u,err,done⟩ := highRead
  exact ⟨s1,simd,v,t,u,rfl,hrun,regs,mem,err,done⟩

end IsaWitness.Chip.GB10.LaneSplit

