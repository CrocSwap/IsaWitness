/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestLoad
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
private theorem adjacent (a b : BitVec 64) (near : (b - a).toNat ≤ 15) :
    (a.toNat / 64 = b.toNat / 64 ∧ a.toNat / 4096 = b.toNat / 4096) ∨
    (b.toNat / 64 = a.toNat / 64 + 1 ∧ a.toNat / 4096 = b.toNat / 4096) ∨
    (a.toNat / 4096 ≠ b.toNat / 4096 ∧ b.toNat / 4096 = (a.toNat / 4096 + 1) % 2^52 ∧
      b.toNat / 64 = (a.toNat / 64 + 1) % 2^58) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub] at near
  omega

theorem gb10_sve_load_boundaries {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor), ∃ pre last,
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      let a := (addr last).toNat
      let b := va.toNat
      ((a / 64 = b / 64 ∧ a / 4096 = b / 4096) ∨
       (b / 64 = a / 64 + 1 ∧ a / 4096 = b / 4096) ∨
       (a / 4096 ≠ b / 4096 ∧ b / 4096 = (a / 4096 + 1) % 2^52 ∧
        b / 64 = (a / 64 + 1) % 2^58)) := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,pre,last,call,split,near,_⟩ :=
    gb10_sve_nearest_load H matched host wb aligned view p hp hit ok above pos isLoad
  have decomp : rows = pre ++ [last] := split
  exact ⟨va,u,z,d,pre,last,call,split,
    adjacent (addr last) va (near last (show last ∈ rows by rw [decomp]; simp)).2⟩

end IsaWitness.Chip.GB10
end
