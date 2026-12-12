/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitTdccReach
import all IsaWitness.Chip.GB10.LaneSplitTdccReach
import all IsaWitness.Chip.GB10.LaneSplitAccess
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
import all IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Chip.GB10.LaneSplitBaseWrite
import all IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
import all IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Arch.Exception.Defs.RestoreCompose
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all IsaWitness.Chip.GB10.LaneSplitEnteredRead
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Release
open IsaWitness.Std.Mem IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

private theorem actualScopeTd {f x dr} (hr : ReachExec imageT f x dr word) (see : Int)
    (seed : AccessDescriptor) {va : BitVec 64} (hv : cfgAt s1 va = some c1)
    {u : State} (hu : ExecInvW changes x u) :
    InScope u va (ad x see seed) c1 := by
  have he := entryInvTd hr see
  have hNonSec := he.1.1.1.2
  have ns : security0 (entered x see).regs = .SS_NonSecure := by
    unfold security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have ht : tmeFlag (entered x see).regs = false := by
    unfold tmeFlag
    rw [execInvW_featureAt_eq he]
    have hf : featureAt x.regs .FEAT_TME = false := by
      unfold featureAt
      rw [(reachExec_execInv startT hr).2.2.2]
      decide +kernel
    rw [hf]; rfl
  obtain ⟨c,sc⟩ := inScope_of_execInvW (reachExec_execInv startT hr).2.1 hu va
    (ad x see seed) he.1.1.1.1.user.el0 ns (.inr rfl) ⟨ht,rfl,rfl,rfl,rfl,rfl⟩
  have eq : cfgAt u va = some c1 := (hu.1.1.2.2.2.2.1 va).trans ((controlTd hr va).trans
    ((controlT va).trans ((Translate.Proof.cfgAt_regs_only beforeX image _ rfl).trans ((beforeW.2.2.2.2.1 _).trans hv))))
  cases Option.some.inj (sc.cfg.symm.trans eq)
  exact sc
private theorem actualReadTd {f x dr} (hr : ReachExec imageT f x dr word) (see : Int) (hx : x.mem = image.mem) {s : State} (rs : s.regs = (entered x see).regs) (ms : s.mem = image.mem)
    (seed : AccessDescriptor) : ∃ t, Mem_read 0xff8#64 8 (ad x see seed) s = .ok 0#64 t ∧
    t.regs = (entered x see).regs ∧ t.mem = image.mem := by
  have ready : ∀ a ∈ (translate c1 (memOf image) (accessOf simd true) 0xff8#64).alts,
      ∃ pa attrs ng gp, a.outcome = .ok pa attrs ng gp ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧
        pa + 8 ≤ 2^56 ∧ ∀ i < 8, ((applyUpdate c1.ee image.mem a.update).get? (pa + i)).isSome := by
    intro a ha
    obtain ⟨⟨attrs,ng,gp,ok⟩,hu⟩ := imageOK ha
    refine ⟨0x20ff8,attrs,ng,gp,ok,?_,by decide,?_⟩
    · intro i hi
      rw [show 0x20ff8 + i = 0x20000 + (0xff8 + i) by omega]
      exact pageReg (0xff8 + i) (Nat.add_lt_add_left hi 0xff8)
    · rw [hu]
      intro i hi
      rw [show 0x20ff8 + i = 0x20000 + (0xff8 + i) by omega]
      exact (backed _ (by omega)).1
  have mx : (entered x see).mem = image.mem := by
    exact hx
  have im : memOf s = memOf image := by unfold memOf; rw [ms]
  have he := entryInvTd hr see
  have hb := (reachExec_execInv startT hr).2.1
  have hm := memPremises_of_execInvW hb he (memPremises_reachExec startT hr imageMPT)
  have sc := inScope_transport (actualScopeTd hr see seed firstScope.cfg he) rs (by rw [im]; unfold memOf; rw [mx])
    (by rw [ms,mx]; exact fun _ h => h)
  have little : runVal (BigEndian (ad x see seed).acctype) s = some false := by
    unfold runVal
    rw [BigEnd.bigEndian_run' _ rfl s ⟨sc.execEL0,sc.aarch64,sc.noA32,sc.aa64el0⟩, rs]
    have l := bigEndian_false_of_execInvW hb he (ad x see seed).acctype rfl
    have sc0 := actualScopeTd hr see seed firstScope.cfg he
    unfold runVal at l
    rw [BigEnd.bigEndian_run' _ rfl _ ⟨sc0.execEL0,sc0.aarch64,sc0.noA32,sc0.aa64el0⟩] at l
    exact l
  have acc : accessOf (ad x see seed) true = accessOf simd true := rfl
  obtain ⟨v,t,completed,post⟩ := memRead2_quantitySingle_run false sc
    (adData x see seed) (memPremises_regs hm he.1.1.1.1.user.el0 rs) width8
    (by unfold inQuantity16; decide +kernel) rfl little
    (fun o => by rw [adPlain] at o; cases o) (by
      rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel, im, ms, acc]
      exact ready)
  obtain ⟨a,ha,pa,_,_,_,ok,regs,mem,bytes,_⟩ := post
  rw [show IsAligned__1 0xff8#64 (8 : Nat) = true by decide +kernel, im, acc] at ha
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := imageOK ha
  rw [hu, ms] at mem bytes
  rw [ho] at ok
  cases ok
  have vz : v = 0#64 := by
    apply zeroOfBytes
    intro i hi
    have e : image.mem.get? (0x20ff8 + i) = some (v.extractLsb' (8 * i) 8) := bytes i hi
    rw [imageGet] at e
    have z : ∀ j : Fin 8, MappedRW.lookupList imageWords (0x20ff8 + j.val) = some 0#8 := by decide +kernel
    exact Option.some.inj (e.symm.trans (z ⟨i,hi⟩))
  subst v
  refine ⟨t,?_,regs.trans rs,mem⟩
  unfold Mem_read
  simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
    PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]

end IsaWitness.Chip.GB10.LaneSplit
