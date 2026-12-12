/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWalkWB
public import IsaWitness.Chip.GB10.SveMemoryFinishEvents
public import IsaWitness.Chip.GB10.St1bBiAllCut
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
public import IsaWitness.Chip.GB10.St1bBiFinishPatternWalk
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Chip.GB10.St1bBiFinishCompleted
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
public import IsaWitness.Chip.GB10.St1bBiFinishFrame
public import IsaWitness.Chip.GB10.St1bBiEmptyOutcome
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Leak Leak.Sve

/-- Exactly one byte write per enabled source lane in ascending lane order. -/
theorem st1bBi_decode_events {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s) (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () z) :
    EventsPrefix s z ∧
    let vl := (lengthAt s.regs).toNat
    let m := pValue (pg x) (St1bBiRegistry.predicateSize vl) s.regs
    let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
    dataVATraceV3 (eventDelta s z) =
      ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i).map
        (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, true)) := by
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBi.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  obtain ⟨_,u,hr,hm,he,ph,good⟩ := sve_memory_finish_events st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBi_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran
  let vl := (lengthAt s.regs).toNat
  obtain ⟨v,seed,vr,vm,ve,cut⟩ := St1bBiRegistry.all_transfer_cut x vl u _ rfl (by rw [hr]; exact safe)
  obtain ⟨vb,vp,vi⟩ := sve_walk_frame ram mem inv (vr.trans hr) (vm.trans hm)
    (Decode.cycleExecReady_sameRegs vr ph)
  obtain ⟨hostV,wbV⟩ := sve_walk_wb ram (vr.trans hr) (vm.trans hm) host wb
  have hq := sveByteWriteQ_accSVEV2 v false true (x.rn.toNat != 31) seed
  rw [vr] at hq
  obtain ⟨pre,tr⟩ := store_success_trace _ _ _ _ _ witFp
    (by rw [vr,hr]; exact ready.aarch64) vb vp hostV wbV vi hq (cut.symm.trans good)
  have ev := ve.trans he
  refine ⟨(EventsPrefix.of_eq ev).trans pre,?_⟩
  have same : eventDelta s z = eventDelta v z := by unfold eventDelta; rw [ev]
  rw [hr] at tr
  rw [same]
  exact tr

end IsaWitness.Chip.GB10
end
