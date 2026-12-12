/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrFinishErrorPrefix
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
import all IsaWitness.Chip.GB10.Ld1bBrFinishTaken
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.Ld1bBrGate
public import IsaWitness.Chip.GB10.Ld1bBrDecodeOutcome
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveMemoryFinishError
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.SveBaseMemory
public import IsaWitness.Chip.GB10.SveDecoderErrorCut
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open Leak RegistryV2 Cycle Cycle.Proof

theorem gb10_ld1bBr_error_prefix {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : Leak.WBMap s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    : ∃ x : Fields, encode x = q.word ∧ EventsPrefix s z ∧
      let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
      let mask := pValue (pg x) n s.regs
      let a := (base x.rn s.regs,offset x.rm s.regs)
      dataVATraceV3 (eventDelta s z) = [] ∨
        ∃ (done : List Nat) (i : Nat) (rest : List Nat),
          ((List.range' 0 n).filter fun j : Nat => Mask.active mask 8 j) = done ++ i :: rest ∧
          dataVATraceV3 (eventDelta s z) = done.map (fun j : Nat => (some (address a j).toNat,1,false)) ∧
          ∃ (u : State) (d : AccessDescriptor), Mem_read (address a i) 1 d u =
            .error (.User (.Error_ExceptionTaken ())) z := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  refine ⟨x,eq,?_⟩
  rw [← eq] at ran
  rcases sve_decoder_error_events ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched
      ram mem inv hy my py) z ran with
    ⟨pre,_,empty⟩ | ⟨_,u,hr,hm,he,ph,bad⟩
  · exact ⟨pre,.inl empty⟩
  have tk := Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv hr hm ph ex z bad
  have kind : ex = .Error_ExceptionTaken () := by cases ex <;> first | contradiction | rfl
  subst ex
  exact Ld1bBrRegistry.finish_error_prefix x _ ready.aarch64 matched ram mem inv host wb he hr hm ph z bad

end IsaWitness.Chip.GB10
end
