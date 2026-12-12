/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePairCount
public import IsaWitness.Chip.GB10.St1bBiFirstExtra
public import IsaWitness.Chip.GB10.St1bBrFirstExtra
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes Leak
set_option autoImplicit false
set_option maxRecDepth 15000

private theorem repeated {xs ys : List (Option Nat × Nat × Bool)}
    {a : Nat} {tail : List (Option Nat × Nat × Bool)}
    (ext : ys = xs ++ (some a,1,true) :: tail)
    (both : ∀ va : Nat, (xs.map Prod.fst ++ ys.map Prod.fst).count (some va) ≤ 2 ∧
      ((xs.map Prod.fst ++ ys.map Prod.fst).count (some va) = 2 ↔
        some va ∈ xs.map Prod.fst ∧ some va ∈ ys.map Prod.fst) ∧
      ((xs.map Prod.fst ++ ys.map Prod.fst).count (some va) = 0 ↔
        some va ∉ xs.map Prod.fst ∧ some va ∉ ys.map Prod.fst)) :
    ∀ va : Nat, ((xs.map Prod.fst ++ ys.map Prod.fst).count (some va) = 2 ↔
      some va ∈ xs.map Prod.fst) := by
  intro va
  rw [(both va).2.1]
  refine ⟨And.left,fun mem => ⟨mem,?_⟩⟩
  rw [ext,List.map_append]
  exact List.mem_append_left _ mem

section
open Forms.Sve.St1bBi
theorem gb10_st1bBi_retry_overlap {real : Type} [SailReal real]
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
    (user : final.regs.PSTATE.EL ≠ EL0) (user₂ : final₂.regs.PSTATE.EL = EL0)
    (size : lanes x 128 = lanes y 128)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128))
    (mask : ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let bad := dataVATraceV3 (eventDelta s final)
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    ∀ va : Nat, ((bad.map Prod.fst ++ retry.map Prod.fst).count (some va) = 2 ↔
      some va ∈ bad.map Prod.fst) := by
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ext⟩ := gb10_st1bBi_first_extra H matched host wb aligned view hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ user user₂ size start mask pos
  exact repeated ext (gb10_sve_pair_count H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p hp hit₂ ok₂)
end

section
open Forms.Sve.St1bBr
theorem gb10_st1bBr_retry_overlap {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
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
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    let retry := dataVATraceV3 (eventDelta s final)
    ∀ va : Nat, ((bad.map Prod.fst ++ retry.map Prod.fst).count (some va) = 2 ↔
      some va ∈ bad.map Prod.fst) := by
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨_,_,_,_,_,_,_,_,_,ext,_⟩ := gb10_st1bBr_first_extra H matched host wb aligned view hit ok user
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ widthEq ok₂ above start masks positive
  exact repeated ext (gb10_sve_pair_count H₂ matched₂ host₂ wb₂ aligned₂ view₂ p hp hit₂ ok₂
    H matched host wb aligned view p hp hit ok)
end

end IsaWitness.Chip.GB10
end
