/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveUndefinedReturn
import all IsaWitness.Chip.GB10.SveUndefinedRegs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import IsaWitness.Chip.GB10.SvePathProfile
import IsaWitness.Chip.GB10.SveEodProfile
import IsaWitness.Chip.GB10.DupSelectedRelease
import IsaWitness.Std.Forms.Sve.Dup.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import IsaWitness.Chip.GB10.SveV2DecodeOutcome
import IsaWitness.Chip.GB10.DupExecuteOutcome
import IsaWitness.Std.Forms.Sve.Dup.Binding
import IsaWitness.Std.Forms.Sve.Dup.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Run.Defs
import IsaWitness.Chip.GB10.PtrueSelectedRelease
import IsaWitness.Std.Forms.Sve.Ptrue.Encode
import IsaWitness.Chip.GB10.SveBodyDecodeOutcome
import IsaWitness.Chip.GB10.PtrueExecuteOutcome
import IsaWitness.Std.Forms.Sve.Ptrue.Binding
import IsaWitness.Std.Forms.Sve.Ptrue.Decode
import IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import IsaWitness.Chip.GB10.Ld1bBrExactQuery
import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import IsaWitness.Chip.GB10.St1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import IsaWitness.Chip.GB10.St1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
set_option maxHeartbeats 1400000

section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open Cycle Cycle.Proof
private theorem gb10_dup_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some dupKey) (ready : Ready dup s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set dup.seeIndex s.regs := by
  obtain ⟨active,_⟩ := sve_selected_word q dup
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set dup.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s dup.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_dup_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  rcases sve_path_profile (fun vl => finish (destination x) vl (width x) x.rn)
      false bti t cfg ph enc matched ran kind with same | ⟨_,u,_,_,_,_,bad⟩
  · exact same
  · obtain ⟨_,_,ok,_⟩ := dup_finish_returns (destination x) (SimdLength.lengthAt t.regs).toNat (width x) x.rn u
    rw [ok] at bad
    cases bad

end

section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

open Cycle Cycle.Proof RegistryV2
private theorem gb10_ptrue_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ptrueKey) (ready : Ready ptrue s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set ptrue.seeIndex s.regs := by
  obtain ⟨active,_⟩ := sve_selected_word q ptrue
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set ptrue.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s ptrue.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_ptrue_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  have same : z.regs = t.regs := by
    rcases sve_path_profile (fun vl => finish (destination x) vl (width x) x.pattern)
      false bti t cfg ph enc matched ran kind with hr | ⟨_,u,_,_,_,_,bad⟩
    · exact hr
    obtain ⟨_,_,ok,_⟩ := ptrue_finish_returns (destination x) (SimdLength.lengthAt t.regs).toNat
      (width x) x.pattern u
    rw [ok] at bad
    cases bad
  exact same

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof Leak.Sve
set_option maxRecDepth 16000

private theorem gb10_ld1bBr_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set ld1bBr.seeIndex s.regs := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  refine memory_same_regs ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
    ram mem inv ?_ ex z ran kind
  intro _ u hr hm live
  exact Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv hr hm live

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

private theorem gb10_st1bBr_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set st1bBr.seeIndex s.regs := by
  have active := (sve_selected_word q st1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  refine memory_same_regs st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv ?_ ex z ran kind
  intro _ u hr hm ph
  have enc : ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact st1bBr_finish_taken x _ u (by rw [hr]; exact ready.aarch64) ph enc
    (by rw [hr]; exact matched) ram mem inv hr hm

end
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

/-- Undefined at any matched word leaves the register file at the dispatch SEE update. -/
theorem gb10_sve_pattern_undefined_regs {real : Type} [SailReal real]
    {w : BitVec 32}
    {s sF sX z : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_Undefined ())) z) :
    ∃ see, z.regs = Register.SEE.set see sX.regs := by
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at bad
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
    exact ⟨_,gb10_whilelo_handler_regs q sX sel ready phase latch mt inv _ z bad rfl⟩
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    exact ⟨_,gb10_cntb_handler_regs q sX sel ready phase latch mt inv _ z bad rfl⟩
  · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
    exact ⟨_,gb10_dup_handler_regs q sX sel ready phase latch mt inv _ z bad rfl⟩
  · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
    exact ⟨_,gb10_ptrue_handler_regs q sX sel ready phase latch mt inv _ z bad rfl⟩
  · have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
    exact ⟨_,gb10_ld1bBr_handler_regs q sX sel ready phase latch mt ram access inv _ z bad rfl⟩
  · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    exact ⟨_,gb10_ld1bBi_handler_regs q sX sel ready phase latch mt ram access inv _ z bad rfl⟩
  · have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
    exact ⟨_,gb10_st1bBr_handler_regs q sX sel ready phase latch mt ram access inv _ z bad rfl⟩
  · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    exact ⟨_,gb10_st1bBi_handler_regs q sX sel ready phase latch mt ram access inv _ z bad rfl⟩

open IsaWitness.Std.Exception

/-- The Undefined handler saves the pre-fetch PC at either target level. -/
theorem gb10_sve_pattern_undefined_return {real : Type} [SailReal real]
    {w : BitVec 32}
    {s sF sX z final : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) final) :
    (final.regs.PSTATE.EL = EL1 ∨ final.regs.PSTATE.EL = EL2) ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = z.regs ∧
      rec.exceptype = .Exception_Uncategorized ∧
      Iesb.Receipt Iesb.entrySub final.regs.PSTATE.EL rec s.regs._PC 0 before final := by
  obtain ⟨see,regs⟩ := gb10_sve_pattern_undefined_regs H matched reach p hp hit bad
  have pc : z.regs._PC = s.regs._PC := by rw [regs]; exact (sve_reached_pc H reach).1
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨before,rec,same,_,kind,levels,_,receipt,level,saved⟩ :=
    gb10_sve_undefined_trace H reach mem q eq matched bad entry
  rw [level,← pc]
  exact ⟨levels,saved,before,rec,same,kind,receipt⟩

end IsaWitness.Chip.GB10
end
