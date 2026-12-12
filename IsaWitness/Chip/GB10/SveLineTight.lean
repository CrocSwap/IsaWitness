/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLastDistance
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
private theorem tight (a b : BitVec 64) (k : Nat) (pos : 0 < k) (bound : (b - a).toNat + k ≤ 16)
    (cross : a.toNat / 64 ≠ b.toNat / 64) (edge : b.toNat % 64 + k = 15) :
    (b - a).toNat = b.toNat % 64 + 1 ∧ a.toNat % 64 = 63 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub] at bound ⊢
  omega

theorem gb10_sve_line_tight {real : Type} [SailReal real]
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
      ((addr last).toNat / 64 ≠ va.toNat / 64 → va.toNat % 64 + rows.length = 15 →
        (va - addr last).toNat = va.toNat % 64 + 1 ∧ (addr last).toNat % 64 = 63) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,_,bound⟩ :=
    gb10_sve_last_distance H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,split,?_⟩
  intro cross edge
  change (va - addr last).toNat + rows.length ≤ 16 at bound
  change 0 < rows.length at pos
  exact tight (addr last) va rows.length pos bound cross edge

end IsaWitness.Chip.GB10
end
