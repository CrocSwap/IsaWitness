/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRetireOrTaken
public import IsaWitness.Chip.GB10.SveMemoryError
public import IsaWitness.Chip.GB10.SveMemoryFetchSat
public import IsaWitness.Chip.GB10.Ld1bBrHandlerFrame
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
public import IsaWitness.Chip.GB10.SveFetchMatch
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveMemoryProfile
import IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Chip.GB10.Ld1bBrExactQuery
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof Leak.Sve
set_option maxRecDepth 16000

private theorem ld1bBr_error {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (nt : IsExceptionTaken ex ≠ true) :
    ex = .Error_Undefined () := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  refine sve_memory_error ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
    ram mem inv ?_ ex z ran nt
  intro _ u hr hm live
  exact Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv hr hm live

theorem ld1bBr_retire_sat :
    let q := Ld1bBrRegistry.query
    (decoder Empty).select q = some ld1bBrKey ∧
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some q.word ∧
      ReachExec s sF sX drawn q.word ∧
      SimdLength.lengthAt sX.regs = 128 ∧
      Forms.Sve.Mask.anyActive (Forms.Sve.Bytes.pValue (Forms.Sve.Ld1bBr.pg Ld1bBrRegistry.fields)
        16 sX.regs) 8 = true ∧
      (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word sX) ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        SveRetireOrTaken (__DecodeExecute (real := real) .__A64 q.word) drawn sX final := by
  let q := Ld1bBrRegistry.query
  obtain ⟨sel,s,sF,sX,c,acc,drawn,H,mem,mt,view,reach,vl,active,word,release⟩ :=
    SveFetchExample.ld1bBr_fetch_sat
  refine ⟨sel,s,sF,sX,c,acc,drawn,H,mem,mt,view,reach,vl,active,word,?_⟩
  intro real _
  obtain ⟨out,clean,_⟩ := release real
  refine sve_retire_or_taken reach H.ready.cfg.debugOff out clean ?_
  obtain ⟨phase,ram,mp,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
  have matched := sve_fetch_match H reach mt
  intro ex z ran nt
  have undef := ld1bBr_error q sX sel ready phase inv.1.1.2.1.2 matched ram mp inv ex z ran nt
  exact ⟨undef,gb10_ld1bBr_handler_frame q sX sel ready phase inv.1.1.2.1.2 matched ram mp inv
    ex z ran (by rw [undef]; rfl)⟩

end IsaWitness.Chip.GB10
end
