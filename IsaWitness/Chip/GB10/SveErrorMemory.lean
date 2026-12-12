/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryErrorMem
public import IsaWitness.Chip.GB10.SveCountAccessMem
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.SveMemoryFinishError
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode

public import IsaWitness.Chip.GB10.SveMemoryFinishError
public import IsaWitness.Chip.GB10.St1bBiFinishTrace
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public import IsaWitness.Chip.GB10.SveStageOneFrame
public import IsaWitness.Chip.GB10.SveStageOneRetires
import all IsaWitness.Chip.GB10.CntbHandlerFrame
import all IsaWitness.Chip.GB10.WhileloHandlerFrame
import all IsaWitness.Chip.GB10.Ld1bBiHandlerFrame
import all IsaWitness.Chip.GB10.St1bBiHandlerFrame
import all IsaWitness.Chip.GB10.SveStageOneRetires
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveSeeProfile
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.SveMemoryTerminal
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
public import IsaWitness.Chip.GB10.SveMemoryOutcome
public import IsaWitness.Std.Kit.Memory.Defs.MemStep
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Std.Base.Decode.Binding.Defs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.CntbSelectedRelease
import IsaWitness.Std.Forms.Sve.Cntb.Encode
public import IsaWitness.Chip.GB10.CntbExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Cntb.Binding
import IsaWitness.Std.Forms.Sve.Cntb.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.WhileloSelectedRelease
import IsaWitness.Std.Forms.Sve.Whilelo.Encode
public import IsaWitness.Chip.GB10.WhileloExecuteOutcome
public import IsaWitness.Std.Forms.Sve.Whilelo.Binding
import IsaWitness.Std.Forms.Sve.Whilelo.Decode
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
public import IsaWitness.Chip.GB10.SveMemoryProfile
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public section
namespace IsaWitness.Chip.GB10
set_option maxHeartbeats 1400000

section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 14000

open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength IsaWitness.Std.SveAccess

private theorem memory_same_regs {real : Type} [SailReal real]
    {model : String} {key : RegistryV2.Key model} (d : RegistryV2.Descriptor key)
    (word : BitVec 32) (s : State) (ready : RegistryV2.Ready d s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {decoder : SailM Unit} {k : Nat → Prog} {invalid : Bool}
    (binding : IsaWitness.Std.Decode.Binding word d.seeIndex decoder)
    (decode : ∀ t : State, ∀ bti, MemStep.MemReady t →
      featureAt t.regs .FEAT_BTI = bti → decoder t =
        (withVL fun vl => gate bti (EodCases.eodW bti
          (if invalid then undefinedBody else checkSVE (k vl)))).run t)
    (_ram : Cycle.DataMemoryBacked s) (_mem : Mem.Store.MemPremises s)
    (inv : Cycle.Proof.ExecInvW [] s s)
    (normal : invalid = false → ∀ u : State, u.regs = Register.SEE.set d.seeIndex s.regs →
      u.mem = s.mem → CycleExecReady u → ∀ e z,
      (k (lengthAt s.regs).toNat).run u = .error (.User e) z → IsExceptionTaken e = true)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set d.seeIndex s.regs := by
  let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have phaseT : CycleExecReady t := cycleExecReady_see s d.seeIndex phase
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have dispatch := binding.dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)
  have mem : MemStep.MemReady t :=
    ⟨cfg.el0,cfg.aarch64,cfg.noAArch32Above,cfg.aa64el0,ready.securityEncoding,
      cfg.implementationParameters⟩
  let bti := featureAt t.regs .FEAT_BTI
  have eq := dispatch.trans (decode t bti mem rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) := by
    rw [eq]
    rcases sve_exact_path k invalid bti t matched with cut | ⟨valid,u,regs,hm,_,_,cut⟩
    · dsimp only at cut
      rw [cut]
      exact (sve_memory_terminal (fun _ => .done) invalid t cfg phaseT enc matched
        (fun _ y _ h => ⟨y,rfl,h⟩)).1.2
    · dsimp only at cut
      rw [cut]
      cases h : (k (lengthAt t.regs).toNat).run u with
      | ok => trivial
      | error e y =>
        cases e with
        | User err =>
          have taken := normal valid u regs hm (Decode.cycleExecReady_sameRegs regs phaseT) err y h
          cases err <;> first | rfl | contradiction
        | _ => trivial
  have step := ((cycleExecReady_iff s).1 phase).1
  have route := (decodeExecute_eq_of_noSee word s step.off clean).trans eq
  rw [route] at ran
  rcases sve_path_profile k invalid bti t cfg phaseT enc matched ran kind with same | ⟨valid,u,regs,hm,_,_,bad⟩
  · exact same
  · have taken := normal valid u regs hm (Decode.cycleExecReady_sameRegs regs phaseT) ex z bad
    cases ex <;> contradiction
end

section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open Cycle Cycle.Proof
private theorem gb10_cntb_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (inv : ExecInvW [] s s) (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set cntb.seeIndex s.regs := by
  obtain ⟨active,_⟩ := sve_selected_word q cntb
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set cntb.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s cntb.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_cntb_body_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  have sv : featureAt t.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full (show MatchesChipFull gb10 t.regs from matched)) (by decide)
  have on : available t.regs = true := by simp [available,sv]
  have en : Forms.Sve.enabled t.regs = true := by simp [Forms.Sve.enabled,sv]
  have same : z.regs = t.regs := by
    refine (sve_eod_profile (checkSVE (finish x.imm4 x.pattern x.rd)) false bti t ph enc matched
      (ex := ex) (t := z) ?_ kind).elim id ?_
    · simpa only [body,Forms.Sve.gate,testRegs,Prog.run_test,on,en,ite_true,Bool.false_eq_true,ite_false] using ran
    · intro h
      rcases sve_check_profile _ t cfg ph enc matched h.2 kind with hr | ⟨u,_,bad⟩
      · exact hr
      obtain ⟨_,ok,_⟩ := cntb_finish_returns x u
      rw [ok] at bad
      cases bad
  exact same
end

section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open Cycle Cycle.Proof SimdLength
private theorem gb10_whilelo_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some whileloKey) (ready : Ready whilelo s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (inv : ExecInvW [] s s) (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set whilelo.seeIndex s.regs := by
  obtain ⟨active,_⟩ := sve_selected_word q whilelo
    (List.mem_cons_self ..) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set whilelo.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s whilelo.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_whilelo_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  let k := fun vl => finish (destination x) vl (width x) (rsize x) x.rn x.rm
  rcases sve_path_profile k false bti t cfg ph enc matched ran kind with same | ⟨_,u,_,_,_,_,bad⟩
  · exact same
  · obtain ⟨_,_,_,ok,_⟩ := whilelo_finish_returns (destination x) (lengthAt t.regs).toNat
      (width x) (rsize x) x.rn x.rm u
    dsimp only [k] at bad
    rw [ok] at bad
    cases bad
end

section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

private theorem gb10_ld1bBi_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set ld1bBi.seeIndex s.regs := by
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran
  exact memory_same_regs ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) ex z ran kind
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

private theorem gb10_st1bBi_handler_regs {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set st1bBi.seeIndex s.regs := by
  have rowMem : (⟨st1bBiKey,st1bBi⟩ : Pattern model) ∈ patterns := by exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  obtain ⟨active,_⟩ := sve_selected_word q st1bBi rowMem sel ready
  obtain ⟨x,eq⟩ := Forms.Sve.St1bBi.encode_onto q.word active.2
  rw [← eq] at ran
  refine memory_same_regs st1bBi (encode x) s ready phase latch matched (k := finish x)
    (invalid := false) (binding x) (decode_eq x) ram mem inv ?_ ex z ran kind
  intro _ u hr hm ph
  have enc : ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact st1bBi_finish_taken x _ u (by rw [hr]; exact ready.aarch64) ph enc
    (by rw [hr]; exact matched) ram mem inv hr hm
end

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength
set_option maxHeartbeats 2000000

theorem gb10_sve_error_memory {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s sF sX z : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    {ex : exception}
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z) :
    z.mem = sX.mem ∨ (ex = .Error_ExceptionTaken () ∧
      ∃ va acc see, SveAbortTrace va acc (Register.SEE.set see sX.regs) z) := by
  have nonsp (key : k = ld1bBiKey ∨ k = st1bBiKey) : (w.extractLsb' 5 5).toNat ≠ 31 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    all_goals first | decide +kernel | exact False.elim ((by decide +kernel : ¬ _) key)
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at bad
  rcases stageKeys h with rfl | rfl | ⟨rfl | rfl,_⟩
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    exact .inl (gb10_cntb_access_mem q sX sel ready phase latch mt z bad)
  · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
    exact .inl (gb10_whilelo_access_mem q sX sel ready phase latch mt inv z bad)
  · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
    obtain ⟨x,hx⟩ := Ld1bBi.encode_onto q.word hit.2
    have ns := nonsp (.inl rfl)
    rw [← eq,← hx,Ld1bBi.field_rn] at ns
    rw [← hx] at bad
    rcases sve_memory_error_mem ld1bBi (Ld1bBi.encode x) sX ready phase latch mt
      (k := Ld1bBi.finish x) (Ld1bBi.binding x) (Ld1bBi.decode_eq x) ram access inv
      (Ld1bRegistry.finish_taken x sX latch mt ram access inv) z bad with same | ⟨tk,u,hr,hm,ph,err⟩
    · exact .inl same
    have he : ex = .Error_ExceptionTaken () := by cases ex <;> first | contradiction | rfl
    subst ex
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,abort⟩ :=
      Ld1bRegistry.finish_abort_trace x sX latch mt ram access inv u hr hm ph z err ns
    have tr := abort.2
    rw [hr] at tr
    exact .inr ⟨rfl,_,_,_,tr⟩
  · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    have hit := (sve_selected_word q st1bBi (by simp [patterns]) sel ready).1
    obtain ⟨x,hx⟩ := St1bBi.encode_onto q.word hit.2
    have ns := nonsp (.inr rfl)
    rw [← eq,← hx,St1bBi.field_rn] at ns
    rw [← hx] at bad
    have enc (u : State) (hr : u.regs = Register.SEE.set st1bBi.seeIndex sX.regs) :
        ThisInstrA64 u.regs := by
      rw [hr]
      exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
    rcases sve_memory_error_mem st1bBi (St1bBi.encode x) sX ready phase latch mt
      (k := St1bBi.finish x) (St1bBi.binding x) (St1bBi.decode_eq x) ram access inv
      (fun y hy my py => st1bBi_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
        py (enc y hy) (by rw [hy]; exact mt) ram access inv hy my) z bad with same | ⟨tk,u,hr,hm,ph,err⟩
    · exact .inl same
    have he : ex = .Error_ExceptionTaken () := by cases ex <;> first | contradiction | rfl
    subst ex
    obtain ⟨_,v,_,vr,_,_,_,_,_,_,_,_,_,_,_,_,abort⟩ :=
      st1bBi_finish_trace x _ u (by rw [hr]; exact ready.aarch64) ph (enc u hr)
        (by rw [hr]; exact mt) ram access inv hr hm (.inl ns) z err
    rw [vr,hr] at abort
    exact .inr ⟨rfl,_,_,_,abort⟩

end IsaWitness.Chip.GB10
end
