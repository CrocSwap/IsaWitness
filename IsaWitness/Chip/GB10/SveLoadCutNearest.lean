/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadDistOrder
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
theorem gb10_sve_load_cut_nearest {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ n, rows.take n ≠ [] →
        ∃ pre last, rows.take n = pre ++ [last] ∧
          (∀ r ∈ pre, (va - addr last).toNat < (va - addr r).toNat) ∧
          ∀ r ∈ rows.take n, (va - addr r).toNat ≤ (va - addr last).toNat → r = last := by
  intro above pos load rows addr
  obtain ⟨va,u,z,d,call,_,ord⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,call,?_⟩
  intro n ne
  have cut := ord.sublist (List.take_prefix n rows).sublist
  let last := (rows.take n).getLast ne
  let pre := (rows.take n).dropLast
  have split : rows.take n = pre ++ [last] := (List.dropLast_concat_getLast ne).symm
  rw [split] at cut
  have strict : ∀ r ∈ pre, (va - addr last).toNat < (va - addr r).toNat :=
    fun r hr => (List.pairwise_append.mp cut).2.2 r hr last List.mem_cons_self
  refine ⟨pre,last,split,strict,?_⟩
  intro r mem le
  rw [split] at mem
  rcases List.mem_append.mp mem with h | h
  · exact False.elim (Nat.not_lt_of_ge le (strict r h))
  · exact List.mem_singleton.mp h

end IsaWitness.Chip.GB10
end
