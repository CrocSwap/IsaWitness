/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
public import IsaWitness.Chip.GB10.SveTraceDistance
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_all_line_hits {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      let rows := dataVATraceV3 (eventDelta s final)
      let line := fun a : Option Nat => (BitVec.ofNat 64 (a.getD 0)).toNat / 64
      ∀ first, rows.head? = some first → line first.1 = va.toNat / 64 →
        ∀ row ∈ rows, line row.1 = va.toNat / 64 := by
  intro above pos key
  obtain ⟨va,u,z,d,byte,call,miss,dist⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos key
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro rows line first head same row mem
  have between (x y : BitVec 64) (near : (y - x).toNat ≤ 15) (last : (va - y).toNat ≤ 15)
      (eq : x.toNat / 64 = va.toNat / 64) : y.toNat / 64 = va.toNat / 64 := by
    rw [BitVec.toNat_sub] at near last
    have bx := x.isLt
    have byy := y.isLt
    have bv := va.isLt
    omega
  have last := (dist row mem).2
  have ordered := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  change rows.Pairwise _ at ordered
  cases e : rows with
  | nil => simp [e] at head
  | cons r rs =>
    rw [e] at head mem ordered
    have h : r = first := Option.some.inj head
    subst first
    rcases List.mem_cons.mp mem with eq | tail
    · rwa [eq]
    · exact between (BitVec.ofNat 64 (r.1.getD 0)) (BitVec.ofNat 64 (row.1.getD 0))
        ((List.pairwise_cons.mp ordered).1 row tail).2 last same

end IsaWitness.Chip.GB10
end
