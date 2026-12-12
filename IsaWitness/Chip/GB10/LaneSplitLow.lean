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
public import IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.SimdReg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000

private noncomputable def initial : State :=
  { s1 with regs := SimdReg.updateZ 0 1#2048 s1.regs }

private theorem initialW : ExecW s1 initial := by
  apply execW_set (fun _ => SimdReg.updateZ 0 1#2048) [Loc.z 0] _ (fun _ => SimdReg.updateZ_frames _ _) s1 s1_inv.1.1
  simp only [List.mem_singleton, forall_eq]
  decide +kernel

private theorem initialScope : InScope initial 0xff8#64 simd c1 :=
  ⟨(initialW.2.2.2.2.1 _).trans firstScope.cfg,firstScope.el0,firstScope.nonsecure,firstScope.kind,firstScope.plain,
    by decide +kernel,firstScope.execEL0,firstScope.aarch64,firstScope.aa64el0,firstScope.noA32,
    firstScope.curSS,firstScope.noSPE,firstScope.debugQuiet,by
      have im : memOf initial = memOf s1 := rfl
      have imm : initial.mem = s1.mem := rfl
      rw [im,imm]
      exact firstScope.descMem⟩

private theorem zeroOfBytes (v : BitVec (8*8))
    (h : ∀ i < 8, v.extractLsb' (8 * i) 8 = 0#8) : v = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun x : BitVec 8 => x.getLsbD (j%8)) (h (j/8) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show j%8 < 8 by omega, decide_true, Bool.true_and,
    show 8*(j/8) + j%8 = j by omega] at e
  simpa using e

-- CORE: the last eight bytes are zero, distinct from the seeded low lane.
private theorem initialLow : ∃ t, Mem_read 0xff8#64 8 simd initial = .ok 0#64 t ∧
    t.regs = initial.regs ∧ t.mem = s1.mem := by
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
  have im : memOf initial = memOf s1 := rfl
  have imm : initial.mem = s1.mem := rfl
  obtain ⟨v,t,completed,post⟩ := memRead2_quantitySingle_run false initialScope
    (rdData .AccessType_ASIMD false (.inr rfl)) (show MemPremises initial from ⟨MappedRW.memPremises.lse2, MappedRW.memPremises.noMTE2, by decide +kernel⟩) width8
    (by unfold inQuantity16; decide +kernel) rfl (by decide +kernel)
    (fun o => by rw [plainSimd] at o; cases o) (by rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel, im, imm]; exact ready)
  obtain ⟨a,ha,pa,_,_,_,ok,regs,mem,bytes,_⟩ := post
  rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel, im] at ha
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := firstOK ha
  rw [hu, imm] at mem bytes
  rw [ho] at ok
  cases ok
  have vz : v = 0#64 := by
    apply zeroOfBytes
    intro i hi
    have e : s1.mem.get? (0x20ff8 + i) = some (v.extractLsb' (8 * i) 8) := bytes i hi
    rw [MappedRW.get?_st] at e
    have z : ∀ j : Fin 8, MappedRW.lookupList (MappedRW.descs false) (0x20ff8 + j.val) = some 0#8 := by decide +kernel
    exact Option.some.inj (e.symm.trans (z ⟨i,hi⟩))
  subst v
  refine ⟨t,?_,regs,mem⟩
  unfold Mem_read
  simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
    PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]

public theorem initialReadSat : ∃ (s : State) (acc : AccessDescriptor) (t : State),
    acc.acctype = .AccessType_ASIMD ∧ (projRegs s).vlow 0 = 1#128 ∧
    Mem_read 0xff8#64 8 acc s = .ok 0#64 t ∧ t.regs = s.regs ∧ t.mem = s.mem :=
  ⟨initial,simd,initialLow.choose,rfl,by decide +kernel,initialLow.choose_spec⟩

end IsaWitness.Chip.GB10.LaneSplit

