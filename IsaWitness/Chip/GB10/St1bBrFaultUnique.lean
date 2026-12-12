/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrErrorPrefix
public import IsaWitness.Chip.GB10.SvePartialUnique
public import IsaWitness.Chip.GB10.St1bBrEventBound
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_st1bBr_fault_unique {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0) :
    EventsPrefix s final ∧
    let rows := dataVATraceV3 (eventDelta s final)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    ∀ row, rows.count row ≤ 1 := by
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨_,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    exact ⟨pre,by simp [empty]⟩
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨pre,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  obtain ⟨_,err⟩ := gb10_st1bBr_error_prefix H reach matched host wb aligned view hit z dec
  refine ⟨pre,?_⟩
  rw [tr]
  rcases err with empty | ⟨x,_,_,done,i,rest,cut,events⟩
  · simp [empty]
  let vl := (lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  obtain ⟨h1,h2⟩ := st1bBr_lanes_bound x s.regs
  obtain ⟨unique,va,count,each,_⟩ := sve_fault_prefix_unique (Bytes.base x.rn s.regs)
    (offset x.rm s.regs).toNat (lanes x vl) (fun j => Mask.active m (width x) j)
    (Nat.le_trans h1 h2) cut (wr := true) events
  exact ⟨unique,va,count,each⟩

end IsaWitness.Chip.GB10
end
