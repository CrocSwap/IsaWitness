/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrErrorPrefix
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.St1bBr Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBr_observed_lane {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {row : Option Nat × Nat × Bool}
    (mem : row ∈ dataVATraceV3 (eventDelta s final)) :
    ∃ x : Fields, encode x = w ∧ (x.rm == 31#5) = false ∧
      let vl := (lengthAt s.regs).toNat
      let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      ∃ j : Nat, j < lanes x vl ∧ Mask.active m (width x) j = true ∧
        row = (some (addr (Int.ofNat j)).toNat,1,true) := by
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨_,_,_,x,word,valid,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
    rw [tr] at mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inside,active⟩ := List.mem_filter.mp hj
    exact ⟨x,word,valid,j,by simpa using inside,active,rfl⟩
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    simp [empty] at mem
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  have ev := gb10_sve_observed_events H reach q eq matched host aligned view ok
  simp only [dec,resultState] at ev
  rw [ev.2.2.2] at mem
  rcases (gb10_st1bBr_error_prefix H reach matched host wb aligned view hit z dec).2 with
    silent | ⟨x,word,valid,done,i,rest,cut,trace⟩
  · simp [silent] at mem
  rw [trace] at mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have full := List.mem_append_left (i :: rest) hj
  rw [← cut] at full
  obtain ⟨inside,active⟩ := List.mem_filter.mp full
  exact ⟨x,word,valid,j,by simpa using inside,active,rfl⟩

end IsaWitness.Chip.GB10
end
