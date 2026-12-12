/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWalkWB
public import IsaWitness.Chip.GB10.SveMemoryFinishEvents
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak
public import IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve
open Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Leak IsaWitness.Std.Leak.Sve
theorem gb10_ld1bBi_decoder_events {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    EventsPrefix s z ∧ ∃ x : Fields, encode x = q.word ∧
      let lanes := Ld1bRegistry.predicateSize (lengthAt s.regs).toNat
      let mask := pValue (pg x) lanes s.regs
      ∃ ptr, (Mask.anyActive mask 8 = true → ptr = Bytes.base x.rn s.regs) ∧
        dataVATraceV3 (eventDelta s z) = ((List.range' 0 lanes).filter fun j : Nat =>
          Mask.active mask 8 j).map (fun j : Nat => (some (address x.imm4.toInt lanes ptr j).toNat, 1, false)) := by
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran
  obtain ⟨_,u,hr,hm,he,ph,ok⟩ := sve_memory_finish_events ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) z ran
  obtain ⟨v,ptr,seed,init,data,vr,vm,ve,baseOk,loaded⟩ :=
    Ld1bRegistry.read_walk x s u z matched hr hm ph ok
  unfold transfer at loaded
  have hv := vr.trans hr
  obtain ⟨back,prem,hI⟩ := sve_walk_frame ram mem inv hv vm (Decode.cycleExecReady_sameRegs vr ph)
  obtain ⟨hostV,wbV⟩ := sve_walk_wb ram hv vm host wb
  have hq := sveByteReadQ_accSVEV2 v false true (x.rn.toNat != 31) seed
  let n := Ld1bRegistry.predicateSize (lengthAt s.regs).toNat
  obtain ⟨pre,tr⟩ := load_success_trace (pValue (pg x) n s.regs) (zt x) data init n
    (address x.imm4.toInt n ptr) witFp hI.1.1.1.1.user.aarch64 back prem hostV wbV hI hq loaded
  have eqE := ve.trans he
  unfold EventsPrefix at pre
  unfold eventDelta at tr
  rw [eqE] at pre tr
  exact ⟨pre,x,eq,ptr,baseOk,tr⟩
end IsaWitness.Chip.GB10
end
