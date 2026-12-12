/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWalkWB
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak
public import IsaWitness.Chip.GB10.SveMemoryFinishEvents
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
import all IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Chip.GB10.Ld1bBrExactQuery
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.Ld1bBrFinishEvents
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open Leak RegistryV2 Cycle Cycle.Proof Leak.Sve
set_option maxRecDepth 16000

theorem gb10_ld1bBr_decoder_events {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    EventsPrefix s z ∧ ∃ x : Fields, encode x = q.word ∧ (x.rm == 31#5) = false ∧
      let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
      let mask := pValue (pg x) n s.regs
      let a := (base x.rn s.regs,offset x.rm s.regs)
      dataVATraceV3 (eventDelta s z) = ((List.range' 0 n).filter fun j : Nat =>
        Mask.active mask 8 j).map (fun j : Nat => (some (address a j).toNat, 1, false)) := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  obtain ⟨valid,u,hr,hm,he,live,ok⟩ := sve_memory_finish_events ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ _ r m p => Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv r m p) z ran
  obtain ⟨pre,tr⟩ := Ld1bBrRegistry.finish_events x _ ready.aarch64 matched ram mem inv hr hm live host wb z ok
  unfold EventsPrefix at pre
  unfold eventDelta at tr
  rw [he] at pre tr
  rw [hr] at tr
  exact ⟨pre,x,eq,valid,tr⟩
end IsaWitness.Chip.GB10
end
