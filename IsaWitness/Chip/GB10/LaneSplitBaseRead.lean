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
public import IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
public import IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.Mem
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 280000

private theorem memBefore : MemPremises beforeX :=
  ⟨MappedRW.memPremises.lse2,MappedRW.memPremises.noMTE2,by decide +kernel⟩

-- CORE: draw consumption does not affect the mapping, byte order, or backed bytes.
private theorem baseRead {s : State} (rs : s.regs = beforeX.regs) (ms : s.mem = s1.mem)
    (seed : AccessDescriptor) : ∃ t, Mem_read 0xff8#64 8 (desc seed) s = .ok 0#64 t ∧
    t.regs = beforeX.regs ∧ t.mem = s1.mem := by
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
  have im : memOf s = memOf s1 := by unfold memOf; rw [ms]
  have sc := inScope_transport (beforeScope seed) rs (by rw [im]; rfl)
    (by rw [ms]; exact fun _ h => h)
  have little : runVal (BigEndian (desc seed).acctype) s = some false := by
    unfold runVal
    rw [BigEnd.bigEndian_run' _ rfl s ⟨sc.execEL0,sc.aarch64,sc.noA32,sc.aa64el0⟩, rs]
    exact congrArg some (show BigEnd.bigEnd0 beforeX.regs = false by decide +kernel)
  have acc : accessOf (desc seed) true = accessOf simd true := rfl
  obtain ⟨v,t,completed,post⟩ := memRead2_quantitySingle_run false sc
    (descData seed) (memPremises_regs memBefore firstScope.execEL0 rs) width8
    (by unfold inQuantity16; decide +kernel) rfl little
    (fun o => by rw [descPlain] at o; cases o) (by
      rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel, im, ms, acc]
      exact ready)
  obtain ⟨a,ha,pa,_,_,_,ok,regs,mem,bytes,_⟩ := post
  rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel, im, acc] at ha
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := firstOK ha
  rw [hu, ms] at mem bytes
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
  refine ⟨t,?_,regs.trans rs,mem⟩
  unfold Mem_read
  simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
    PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]

public theorem baseReadSat : ∃ s : State, (projRegs s).vlow 0 = 1#128 ∧ rd64 1#5 s.regs = 0xff8#64 ∧
    ∀ seed, ∃ t, Mem_read 0xff8#64 8 (accASIMD0 .MemOp_LOAD false true seed s.regs) s = .ok 0#64 t ∧
    t.regs = s.regs ∧ t.mem = s.mem :=
  ⟨beforeX, by decide +kernel, by decide +kernel, fun seed => baseRead rfl rfl seed⟩

end IsaWitness.Chip.GB10.LaneSplit

