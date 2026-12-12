/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiNextFault
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.St1bBiShortMask
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public import IsaWitness.Chip.GB10.St1bBiRetryPrefix
public import IsaWitness.Chip.GB10.St1bBrRetryPrefix
public import IsaWitness.Chip.GB10.SveStoreNoRead
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes SimdLength Leak
open scoped List
set_option autoImplicit false

theorem sve_retry_obs_split {bad retry : List (Option Nat × Nat × Bool)}
    (pre : bad <+: retry) (_pos : 0 < bad.length) (later : bad.length < retry.length)
    (onlyWrites : ∀ row ∈ retry, ∃ va, row = (some va,1,true)) :
    ∀ project : Option Nat → BitVec 64,
    let obs := fun rs : List (Option Nat × Nat × Bool) =>
      rs.map fun (r : Option Nat × Nat × Bool) => (r.2.2,project r.1,r.2.1)
    let flat : List (Option Nat × Nat × Bool) → List (Bool × BitVec 64) := fun rs : List (Option Nat × Nat × Bool) => (obs rs).flatMap fun (a : Bool × BitVec 64 × Nat) =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let rest := retry.drop bad.length
    obs retry = obs bad ++ obs rest ∧
      (obs retry).take bad.length = obs bad ∧
      flat retry = flat bad ++ flat rest ∧
      (flat retry).drop bad.length = flat rest ∧
      (flat rest).length = retry.length - bad.length ∧ 0 < (flat rest).length := by
  intro project obs flat rest
  let f := fun row : Option Nat × Nat × Bool => (true,project row.1)
  have simplify (xs : List (Option Nat × Nat × Bool)) (sub : xs ⊆ retry) : flat xs = xs.map f := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨va,rfl⟩ := onlyWrites a (sub List.mem_cons_self)
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      change [(true,project (some va) + 0#64)] ++ flat xs = _
      rw [tail,BitVec.add_zero]
      rfl
  have split : bad ++ rest = retry := by
    simpa only [← List.prefix_iff_eq_take.mp pre] using List.take_append_drop bad.length retry
  have first : obs retry = obs bad ++ obs rest := by
    unfold obs
    rw [← List.map_append,split]
  have len : (obs bad).length = bad.length := by simp [obs]
  have blen : (flat bad).length = bad.length := by rw [simplify bad pre.subset,List.length_map]
  have full : flat retry = flat bad ++ flat rest := by
    unfold flat
    rw [first,List.flatMap_append]
  have rlen : (flat rest).length = retry.length - bad.length := by
    rw [simplify rest (List.drop_subset _ _),List.length_map,List.length_drop]
  refine ⟨first,?_,full,?_,rlen,by omega⟩
  · rw [first,List.take_left' len]
  · rw [full,List.drop_left' blen]


section
open Forms.Sve.St1bBi
theorem gb10_st1bBi_retry_obs_split {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBi.mask = st1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (size : lanes x 128 = lanes y 128)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128))
    (mask : ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length)
    (later : (dataVATraceV3 (eventDelta s final)).length <
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let bad := dataVATraceV3 (eventDelta s final)
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    ∀ project : Option Nat → BitVec 64,
    let obs := fun rs : List (Option Nat × Nat × Bool) =>
      rs.map fun (r : Option Nat × Nat × Bool) => (r.2.2,project r.1,r.2.1)
    let flat : List (Option Nat × Nat × Bool) → List (Bool × BitVec 64) := fun rs : List (Option Nat × Nat × Bool) => (obs rs).flatMap fun (a : Bool × BitVec 64 × Nat) =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let rest := retry.drop bad.length
    obs retry = obs bad ++ obs rest ∧
      (obs retry).take bad.length = obs bad ∧
      flat retry = flat bad ++ flat rest ∧
      (flat retry).drop bad.length = flat rest ∧
      (flat rest).length = retry.length - bad.length ∧ 0 < (flat rest).length := by
  intro bad retry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pre,_⟩ := gb10_st1bBi_retry_prefix
    H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂
    user size start mask pos
  apply sve_retry_obs_split (pre (Nat.le_of_lt later)) pos later
  exact gb10_sve_store_only H₂ matched₂ host₂ wb₂ aligned₂ view₂ ⟨st1bBiKey,st1bBi⟩
    (by simp [patterns]) hit₂ ok₂ (.inr rfl)
end

section
open Forms.Sve.St1bBr
theorem gb10_st1bBr_retry_obs_split {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBr.mask = st1bBr.value)
    (widthEq : width x = width y)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (above : final₂.regs.PSTATE.EL ≠ EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat)
    (masks : ∀ i : Nat, i < lanes x 128 →
      Mask.active (pValue (pg x) 16 s.regs) (width x) i =
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length)
    (later : (dataVATraceV3 (eventDelta s₂ final₂)).length <
      (dataVATraceV3 (eventDelta s final)).length) :
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    let retry := dataVATraceV3 (eventDelta s final)
    ∀ project : Option Nat → BitVec 64,
    let obs := fun rs : List (Option Nat × Nat × Bool) =>
      rs.map fun (r : Option Nat × Nat × Bool) => (r.2.2,project r.1,r.2.1)
    let flat : List (Option Nat × Nat × Bool) → List (Bool × BitVec 64) := fun rs : List (Option Nat × Nat × Bool) => (obs rs).flatMap fun (a : Bool × BitVec 64 × Nat) =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let rest := retry.drop bad.length
    obs retry = obs bad ++ obs rest ∧
      (obs retry).take bad.length = obs bad ∧
      flat retry = flat bad ++ flat rest ∧
      (flat retry).drop bad.length = flat rest ∧
      (flat rest).length = retry.length - bad.length ∧ 0 < (flat rest).length := by
  intro bad retry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pre,_⟩ := gb10_st1bBr_retry_prefix
    H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ widthEq ok₂
    above start masks positive
  have sub : bad <+: retry := List.prefix_iff_eq_take.mpr (pre (Nat.le_of_lt later)).symm
  apply sve_retry_obs_split sub positive later
  exact gb10_sve_store_only H matched host wb aligned view ⟨st1bBrKey,st1bBr⟩
    (by simp [patterns]) hit ok (.inl rfl)
end

end IsaWitness.Chip.GB10
end
