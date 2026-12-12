/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.SveDecoderErrorEvents
public import IsaWitness.Chip.GB10.SveStageOneEntry
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveEmptyMask
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SveSpEvents
public import IsaWitness.Chip.GB10.SveWalkControls
import all IsaWitness.Chip.GB10.S3StraddleSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
public import IsaWitness.Chip.GB10.Ld1bBiAbortTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public import IsaWitness.Chip.GB10.Ld1bWalkLevel
import IsaWitness.Chip.GB10.SveActiveBase
import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
import all IsaWitness.Chip.GB10.Ld1bBiSeedCut
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
public import IsaWitness.Chip.GB10.Ld1bAbortPost
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiExactQuery
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bBiInactiveRelease
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
public import IsaWitness.Chip.GB10.Ld1bBiGuardRelease
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.Ld1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
public import IsaWitness.Chip.GB10.SveMemoryFinishError
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
public import IsaWitness.Chip.GB10.SveBaseMemory
public import IsaWitness.Chip.GB10.SveMemoryErrorMem
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

namespace Ld1bRegistry

open Leak Leak.Sve

theorem finish_read_prefix (x : Fields) (s : State)
    (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (t : State) (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t)
    {start sF : State} {c : Translate.Cfg} {a : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp start c a) (reach : ReachExec start sF s drawn w)
    (host : Translate.runVal (TranslationRegime EL0) start = some .Regime_EL20)
    (wb : WBMap {start with mem := s.mem})
    {ex : exception} (z : State)
    (ran : (finish x (lengthAt s.regs).toNat).run t = .error (.User ex) z) :
    let n := predicateSize (lengthAt s.regs).toNat
    EventsPrefix t z ∧
        (dataVATraceV3 (eventDelta t z) = [] ∨
         ex = .Error_ExceptionTaken () ∧
           ∃ (done : List Nat) (j : Nat) (rest : List Nat) (cut : State) (acc : AccessDescriptor),
             ((List.range' 0 n).filter fun i : Nat => Mask.active (pValue (pg x) n s.regs) 8 i) = done ++ j :: rest ∧
             dataVATraceV3 (eventDelta t z) =
               done.map (fun i : Nat => (some ((address x.imm4.toInt n (Bytes.base x.rn s.regs)) i).toNat,1,false)) ∧
             Mem_read ((address x.imm4.toInt n (Bytes.base x.rn s.regs)) j) 1 acc cut = .error (.User ex) z) := by
  let vl := (lengthAt s.regs).toNat
  let n := predicateSize vl
  let m := pValue (pg x) n t.regs
  obtain ⟨u,b,i,d,seed,ur,um,ue,eq⟩ := seed_base x vl t m rfl
  let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed t.regs
  let k := transfer x m i d acc
  have mt : MatchesChipFull gb10 t.regs := by rw [tr]; exact matched
  rcases sve_base_events x.rn (Mask.anyActive m 8) (k b)
    (.peek (Bytes.base x.rn) k) u
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ mt) (eq.symm.trans ran) with
    saved | ⟨v,vr,vm,ve,bad⟩
  · have e := noDataV3_of_events_eq (s := t) (t := z) (saved.trans ue)
    exact ⟨e.1,.inl e.2.2⟩
  have rv := vr.trans ur
  have pv := Decode.cycleExecReady_sameRegs (t := v) rv phase
  obtain ⟨back,prem,hI⟩ := sve_walk_frame ram mem inv (rv.trans tr) (vm.trans (um.trans tm)) pv
  have hq : SveByteReadQ v 1 acc := by
    unfold acc
    rw [← rv]
    exact sveByteReadQ_accSVEV2 v false true _ seed
  obtain ⟨hv,wv⟩ := sve_walk_controls H reach (rv.trans tr) host (by rw [vm,um,tm]; exact wb)
  have trace (a : BitVec 64) (err : (k a).run v = .error (.User ex) z) :
      Mask.anyActive m 8 = true ∧ EventsPrefix t z ∧
            (dataVATraceV3 (eventDelta t z) = [] ∨
             ex = .Error_ExceptionTaken () ∧
               ∃ (done : List Nat) (j : Nat) (rest : List Nat) (cut : State) (acc : AccessDescriptor),
                 ((List.range' 0 n).filter fun i : Nat => Mask.active (m) 8 i) = done ++ j :: rest ∧
                 dataVATraceV3 (eventDelta t z) =
                   done.map (fun i : Nat => (some ((address x.imm4.toInt n a) i).toNat,1,false)) ∧
                 Mem_read ((address x.imm4.toInt n a) j) 1 acc cut = .error (.User ex) z) := by
    obtain ⟨kind,pre,done,j,rest,cut,splitEq,_,_,badRead,ev⟩ :=
      load_fault_trace m (zt x) d i n (address x.imm4.toInt n a) S3StraddleSat.witFp
        hI.1.1.1.1.user.aarch64 back prem hv wv hI hq err
    have hit : j ∈ ((List.range' 0 n).filter fun i : Nat => Mask.active m 8 i) := by
      rw [splitEq]
      simp
    have active := (List.mem_filter.mp hit).2
    have on : Mask.anyActive m 8 = true := by
      apply Classical.byContradiction
      intro off
      have empty := (ld1b_inactive_mask m).1 (Bool.eq_false_iff.mpr off)
      rw [empty,sve_active_zero] at active
      contradiction
    have same := ve.trans ue
    unfold eventDelta at ev
    rw [same] at ev
    exact ⟨on,(EventsPrefix.of_eq same).trans pre,.inr ⟨by cases kind; rfl,
      done,j,rest,cut,acc,splitEq,ev,badRead⟩⟩
  split at bad
  · rw [Prog.run_peek,rv,tr] at bad
    have result := (trace _ bad).2
    have mask : m = pValue (pg x) n s.regs := by unfold m; rw [tr]; rfl
    rw [mask] at result
    exact result
  · rename_i off
    exact (off (trace _ bad).1).elim

end Ld1bRegistry
open Leak Ld1bRegistry Exception.SvcDecode
/-- A reached immediate byte load that fails has an empty trace or
exactly the reads preceding a failing active lane, in original lane order. -/
theorem gb10_ld1bBi_read_prefix {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z) :
    ∀ x : Fields, encode x = w →
      let n := predicateSize (lengthAt s.regs).toNat
      EventsPrefix sX z ∧
          (dataVATraceV3 (eventDelta sX z) = [] ∨
           ex = .Error_ExceptionTaken () ∧
             ∃ (done : List Nat) (j : Nat) (rest : List Nat) (cut : State) (acc : AccessDescriptor),
               ((List.range' 0 n).filter fun i : Nat => Mask.active (pValue (pg x) n s.regs) 8 i) = done ++ j :: rest ∧
               dataVATraceV3 (eventDelta sX z) =
                 done.map (fun i : Nat => (some ((address x.imm4.toInt n (Bytes.base x.rn s.regs)) i).toNat,1,false)) ∧
               Mem_read ((address x.imm4.toInt n (Bytes.base x.rn s.regs)) j) 1 acc cut = .error (.User ex) z) := by
  intro x eq
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
  have mt := sve_fetch_match H reach matched
  have latch := inv.1.1.2.1.2
  rw [← eq] at ran
  rcases sve_decoder_error_events ld1bBi (encode x) sX ready phase latch mt
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram access inv
    (fun _ => Ld1bRegistry.finish_taken x sX latch mt ram access inv) z ran with
    ⟨pre,_,empty⟩ | ⟨_,u,hr,hm,he,ph,err⟩
  · exact ⟨pre,.inl empty⟩
  obtain ⟨⟨pa,update,tr,hmx⟩,gx,px,_⟩ := sve_stage_one_entry H reach aligned view
  have result := Ld1bRegistry.finish_read_prefix x sX mt ram access inv u hr hm ph H reach host
    (by rw [hmx]; exact sve_fetch_update_wb H wb pa update tr) z err
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  have ptr : Bytes.base x.rn sX.regs = Bytes.base x.rn s.regs := by
    simp [Bytes.base,sp,gx]
  dsimp only at result
  rw [SveFetchExample.length_frame H reach,ptr] at result
  unfold pValue at result
  rw [px] at result
  obtain ⟨pre,rows⟩ := result
  have delta : eventDelta u z = eventDelta sX z := by unfold eventDelta; rw [he]
  rw [delta] at rows
  exact ⟨(EventsPrefix.of_eq he).trans pre,rows⟩

end IsaWitness.Chip.GB10
end
