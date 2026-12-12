/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWalkWB
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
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

theorem finish_error_rows (x : Fields) (s : State)
    (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (t : State) (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s)
    {ex : exception} (z : State)
    (ran : (finish x (lengthAt s.regs).toNat).run t = .error (.User ex) z) :
    EventsPrefix t z ∧ (dataVATraceV3 (eventDelta t z)).length < (predicateSize (lengthAt s.regs).toNat) + 1 ∧
      ∀ row ∈ dataVATraceV3 (eventDelta t z), ∃ va, row = (some va,1,false) := by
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
  · obtain ⟨pre,_,empty⟩ := noDataV3_of_events_eq (saved.trans ue)
    exact ⟨pre,by rw [empty]; simp,by rw [empty]; simp⟩
  have rv := vr.trans ur
  have pv := Decode.cycleExecReady_sameRegs (t := v) rv phase
  obtain ⟨back,prem,hI⟩ := sve_walk_frame ram mem inv (rv.trans tr) (vm.trans (um.trans tm)) pv
  have hq : SveByteReadQ v 1 acc := by
    unfold acc
    rw [← rv]
    exact sveByteReadQ_accSVEV2 v false true _ seed
  obtain ⟨hv,wv⟩ := sve_walk_wb ram (rv.trans tr) (vm.trans (um.trans tm)) host wb
  have trace (a : BitVec 64) (err : (k a).run v = .error (.User ex) z) : EventsPrefix t z ∧ (dataVATraceV3 (eventDelta t z)).length < (predicateSize (lengthAt s.regs).toNat) + 1 ∧
      ∀ row ∈ dataVATraceV3 (eventDelta t z), ∃ va, row = (some va,1,false) := by
    have fault := load_fault_trace m (zt x) d i n (address x.imm4.toInt n a) S3StraddleSat.witFp
      hI.1.1.1.1.user.aarch64 back prem hv wv hI hq err
    obtain ⟨_,pre,done,j,rest,_,cutAt,_,_,_,rows⟩ := fault
    have delta : eventDelta t z = eventDelta v z := by unfold eventDelta; rw [(ve.trans ue)]
    refine ⟨(EventsPrefix.of_eq (ve.trans ue)).trans pre,?_,?_⟩
    · rw [delta,rows,List.length_map]
      have bound := List.length_filter_le (fun j : Nat => Mask.active m 8 j) (List.range' 0 n)
      rw [cutAt,List.length_append,List.length_cons,List.length_range'] at bound
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) bound)
    · rw [delta,rows]
      intro row hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨_,rfl⟩
  split at bad
  · rw [Prog.run_peek] at bad
    exact trace _ bad
  · exact trace b bad

end Ld1bRegistry
end IsaWitness.Chip.GB10
end
