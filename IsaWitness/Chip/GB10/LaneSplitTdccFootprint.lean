/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitTdccAbort
import all IsaWitness.Chip.GB10.LaneSplitTdccAbort
import all IsaWitness.Chip.GB10.LaneSplitHighEvents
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
import all IsaWitness.Chip.GB10.LaneSplitAccess
import all IsaWitness.Chip.GB10.LaneSplitEnteredRead
import all IsaWitness.Chip.GB10.LaneSplitWritten
import all IsaWitness.Chip.GB10.LaneSplitLowEvents
import all IsaWitness.Chip.GB10.LaneSplitImageWB
import all IsaWitness.Std.Cycle.Proof.TypedBytesDefsV3
import all IsaWitness.Std.Arch.Memory.Internal.CallPlan
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.ChainWalk.Defs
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

open IsaWitness.Std.Leak IsaWitness.Std.Leak.TypedMem
private theorem wbT : WBMap imageT :=
  fun va c h => imageWB va c ((controlT va).symm.trans h)

set_option maxHeartbeats 2300000 in
private theorem lowBytesTd {f x dr} (hr : ReachExec imageT f x dr word) (see : Int)
    (hx : x.mem = image.mem) {s t : State} (rs : s.regs = (entered x see).regs)
    (ms : s.mem = image.mem) (ts : s.tags = x.tags) (seed : AccessDescriptor)
    (ok : Mem_read 0xff8#64 8 (ad x see seed) s = .ok 0#64 t) :
    EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ VaRange false 0xff8#64 8 b := by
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
  have host : c1.regime = .Regime_EL20 := by
    suffices ∀ r : Regime, (match r with | .Regime_EL20 => true | _ => false) = true →
        r = .Regime_EL20 from this c1.regime (by decide +kernel)
    intro r
    cases r <;> simp
  have cfg := (controlTd hr 0#64).trans scopeT.cfg
  have reg := (Translate.Proof.cfgAt_facts cfg).choose_spec.regime.trans (congrArg some host)
  obtain ⟨_,ram,ha,_⟩ := reachExec_execInv startT hr
  have rel : Rel2.isReleaseAccType (ad x see seed) := ⟨.inr rfl,ns,ht,rfl,rfl,rfl,rfl,rfl⟩
  have inv : ExecInvW changes x s := execInvW_same rs (ms.trans hx.symm) ts he
  rw [memRead_eq _ _ _ width8, memReadPair_model _ _ _ _ width8] at ok
  exact (read2_bytesV3 changesOK ha ram (memPremises_reachExec startT hr imageMPT)
    reg (wbMap_of_reachExec startT hr wbT) he.1.1.1.1.user.el0 rel
    (adData x see seed) 0xff8#64 8 false width8 (by simp)
    (fun o => by rw [adPlain] at o; cases o) s _ t inv ok).2
private theorem actualHighECTd {f x dr} (hr : ReachExec imageT f x dr word) (see : Int) (hx : x.mem = image.mem)
    (bits : BitVec 2048) {u : State} (r : u.regs = (written x see bits).regs) (m : u.mem = image.mem)
    (seed : AccessDescriptor) :
    ∃ t, Mem_read 0x1000#64 8 (ad x see seed) u = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [] ∧ ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 := by
  have im : memOf u = memOf image := by unfold memOf; rw [m]
  have h := writtenInvTd hr see bits
  have hw := h.1.1
  have sc0 := actualScopeTd hr see seed nextScope.cfg h
  have mx : (written x see bits).mem = image.mem := hx
  have sc := inScope_transport sc0 r (by rw [im]; unfold memOf; rw [mx]) (by rw [m,mx]; exact fun _ h => h)
  have ma := memPremises_of_execInvW (reachExec_execInv startT hr).2.1 h
    (memPremises_reachExec startT hr imageMPT)
  have memory := memPremises_regs ma sc0.execEL0 r
  have inv : ExecInvW [] u u := execInvW_start [] u
    (UserView.Decode.cycleExecReady_sameRegs r hw.1)
    (r ▸ hw.2.1) (r ▸ hw.2.2.1) (r ▸ hw.2.2.2.1)
  have data := adData x see seed
  have faults : ∀ a ∈ (translate c1 (memOf u)
      (accessOf (ad x see seed) (IsAligned__1 0x1000#64 (8 : Nat))) 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l := by
    rw [im, show IsAligned__1 0x1000#64 (8 : Nat) = true by decide +kernel,
      show accessOf (ad x see seed) true = accessOf simd true from rfl]
    exact imageFault
  have q : inQuantity16 0x1000#64 8 := by unfold inQuantity16; decide +kernel
  have host : c1.regime = .Regime_EL20 := by
    suffices ∀ r : Regime, (match r with | .Regime_EL20 => true | _ => false) = true →
        r = .Regime_EL20 from this c1.regime (by decide +kernel)
    intro r
    cases r <;> simp
  have ht := abort_terminal_cfgV3 (n := 8) inv sc host data.data (IsAligned__1 0x1000#64 (8 : Nat)) faults
  obtain ⟨z,err,_,pref,trace,_⟩ := memRead_quantity_fault_taken_with_terminal
    (terminal := fun t => (∀ q, cfgAt t q = cfgAt u q) ∧ EventsPrefix u t ∧
      dataVATraceV3 (eventDelta u t) = [] ∧ ∃ alt ∈ (translate c1 (memOf u)
        (accessOf (ad x see seed) (IsAligned__1 0x1000#64 (8 : Nat))) 0x1000#64).alts,
      t.mem = applyUpdate c1.ee u.mem alt.update)
    memory width8 rfl (readAlignmentGuard_of_unordered sc data memory (adPlain x see seed)) q ht
  obtain ⟨t,bad,ec⟩ := memRead_quantity_fault_taken_with_terminal memory width8 rfl
    (readAlignmentGuard_of_unordered sc data memory (adPlain x see seed)) q
    (translateData_fault_taken_with_terminal sc data.data _ faults
      (abort_ec_terminal inv.1.1 (acc := ad x see seed) rfl _ rfl))
  cases err.symm.trans bad
  exact ⟨_,err,pref,trace,ec⟩

end IsaWitness.Chip.GB10.LaneSplit
