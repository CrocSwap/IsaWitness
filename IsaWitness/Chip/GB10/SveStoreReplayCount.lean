/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveStoreReplay
public import IsaWitness.Chip.GB10.SveCycleUnique
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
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

open Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

private theorem replay_count {xs ys : List (Option Nat × Nat × Bool)}
    (replay : xs = ys) (once : ∀ va : Nat, (xs.map Prod.fst).count (some va) ≤ 1)
    (va : Nat) : ((xs ++ ys).map Prod.fst).count (some va) =
      if some va ∈ xs.map Prod.fst then 2 else 0 := by
  subst ys
  rw [List.map_append,List.count_append]
  split
  · rename_i h
    have pos := List.count_pos_iff.mpr h
    have hi := once va
    omega
  · rename_i h
    rw [List.count_eq_zero_of_not_mem h]

open Forms.Sve.St1bBr in
theorem gb10_st1bBr_replay_count {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user₂ : final₂.regs.PSTATE.EL = EL0)
    (ptr : Bytes.base x.rn s.regs = Bytes.base x.rn s₂.regs)
    (mask : pValue (pg x) 16 s.regs = pValue (pg x) 16 s₂.regs)
    (index : offset x.rm s.regs = offset x.rm s₂.regs) :
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    ∀ va : Nat, ((xs ++ ys).map Prod.fst).count (some va) =
      if some va ∈ xs.map Prod.fst then 2 else 0 := by
  have replay := gb10_st1bBr_replay H matched host wb aligned view hit ok user
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ ok₂ user₂ ptr mask index
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have once := (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.2.1
  exact replay_count replay once

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_replay_count {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user₂ : final₂.regs.PSTATE.EL = EL0)
    (ptr : Bytes.base x.rn s.regs = Bytes.base x.rn s₂.regs)
    (mask : pValue (pg x) 16 s.regs = pValue (pg x) 16 s₂.regs) :
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    ∀ va : Nat, ((xs ++ ys).map Prod.fst).count (some va) =
      if some va ∈ xs.map Prod.fst then 2 else 0 := by
  have replay := gb10_st1bBi_replay H matched host wb aligned view hit ok user
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ ok₂ user₂ ptr mask
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have once := (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.2.1
  exact replay_count replay once

end IsaWitness.Chip.GB10
end
