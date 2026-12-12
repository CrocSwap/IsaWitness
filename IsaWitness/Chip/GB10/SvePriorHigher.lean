/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
private theorem higher (a b f : BitVec 64) (near : (f - a).toNat ≤ 15)
    (later : (f - b).toNat ≤ (f - a).toNat) (cross : b.toNat / 4096 ≠ f.toNat / 4096) :
    f.toNat % 4096 < a.toNat % 4096 ∧ a.toNat / 4096 = b.toNat / 4096 := by
  have ha := a.isLt
  have hb := b.isLt
  have hf := f.isLt
  simp only [BitVec.toNat_sub] at near later
  omega

theorem gb10_sve_prior_higher {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8), ∃ pre last,
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      ((addr last).toNat / 4096 ≠ va.toNat / 4096 →
        ∀ r ∈ rows, va.toNat % 4096 < (addr r).toNat % 4096 ∧
          (addr r).toNat / 4096 = (addr last).toNat / 4096) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,near,closest⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,split,?_⟩
  intro cross r hr
  refine higher (addr r) (addr last) va (near r hr).2 ?_ cross
  have decomp : rows = pre ++ [last] := split
  rw [decomp] at hr
  rcases List.mem_append.mp hr with h | h
  · exact Nat.le_of_lt (closest r h)
  · simp [List.mem_singleton.mp h]

end IsaWitness.Chip.GB10
end
