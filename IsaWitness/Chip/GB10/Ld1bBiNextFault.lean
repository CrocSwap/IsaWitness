/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBiFaultUnique
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.SveByteNoDup
import all IsaWitness.Std.Kit.SimdLengthQuery
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.Ld1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_ld1bBi_next_fault {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (count : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let addr := address x.imm4.toInt 16 (Bytes.base x.rn s.regs)
    let enabled := (List.range' 0 16).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) 8 i
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ (j : Nat) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (d : AccessDescriptor),
      enabled[rows.length]? = some j ∧
      some (addr j).toNat ∉ rows.map Prod.fst ∧
      ReachExec s sF sX drawn (encode x) ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_read (addr j) 1 d u = .error (.User (.Error_ExceptionTaken ())) z := by
  intro addr enabled rows
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    simp [empty] at count
  obtain ⟨q,eq,_⟩ := sve_fetch_query (encode x) p hp hit
  obtain ⟨_,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  rw [tr] at count
  rcases (gb10_ld1bBi_read_prefix H reach matched aligned view host wb hit z dec x rfl).2 with
    empty | ⟨exEq,done,j,rest,u,d,cut,events,call⟩
  · simp [empty] at count
  subst ex
  rw [gb10_sve_length matched] at cut events call
  change enabled = done ++ j :: rest at cut
  have trace : rows = done.map (fun i : Nat => (some (addr i).toNat,1,false)) := tr.trans events
  refine ⟨j,drawn,sF,sX,z,u,d,?_,?_,reach,dec,call⟩
  · rw [trace,List.length_map,cut,List.getElem?_append_right (by omega),Nat.sub_self]
    rfl
  · have unique : (enabled.map (fun i : Nat => (addr i).toNat)).Nodup :=
      sve_byte_nodup (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) 16
        (fun i : Nat => Mask.active (pValue (pg x) 16 s.regs) 8 i) (by decide)
    rw [cut] at unique
    have sep := (List.pairwise_append.mp (List.pairwise_map.mp unique)).2.2
    rw [trace,List.map_map]
    intro mem
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    exact sep i hi j List.mem_cons_self (Option.some.inj eq)

end IsaWitness.Chip.GB10
end
