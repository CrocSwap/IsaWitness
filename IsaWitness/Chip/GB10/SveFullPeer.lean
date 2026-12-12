/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveShortPeer
public import IsaWitness.Chip.GB10.SveFullTraceRetires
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
theorem gb10_sve_full_peer {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)

    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,BitVec.ofNat 64 (row.1.getD 0),row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (before : BitVec 64 → BitVec 8) (k : Nat),
    let probe := fun (value : BitVec 8) va =>
      if (true,va) ∈ bytes.take k then value else before va
    ∀ (project : Option Nat → BitVec 64) (n : Nat) (payload : BitVec 64 → BitVec 8),
    let rows₂ := dataVATraceV3 (eventDelta s₂ final₂)
    let accesses₂ := rows₂.map fun row => (row.2.2,project row.1,row.2.1)
    let peer := accesses₂.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let after := fun value va => if (true,va) ∈ peer.take n then payload va else probe value va
    min k rows.length = 16 → after 0 = after 1 →
      rows₂.length = 16 ∧ 16 ≤ n ∧ (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) ∧
      final₂.regs.PSTATE.EL = EL0 ∧ final₂.regs._PC = s₂.regs._PC + 4#64 := by
  intro rows accesses bytes before k probe project n payload rows₂ accesses₂ peer after full hidden
  have short := gb10_sve_short_peer H matched host wb aligned view p hp hit ok store before k peer
  have lower : 16 ≤ (peer.take n).length := by
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨va,_,diff⟩ := short n payload (show (peer.take n).length < min k rows.length by omega)
    exact diff (congrFun hidden va)
  have flat : peer = rows₂.map (fun r => (r.2.2,project r.1)) :=
    (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project
      (fun xs i => xs.take i) (by intro i; simp) (by intros; rfl) (by intros; rfl) n).2.1
  rw [List.length_take,flat,List.length_map] at lower
  have upper : rows₂.length ≤ 16 :=
    (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).1
  have size : rows₂.length = 16 := by omega
  obtain ⟨user,_,pc,_⟩ :=
    (gb10_sve_full_trace_retires H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 size
  refine ⟨size,by omega,?_,user,pc⟩
  obtain ⟨va,_,diff⟩ := short 0 payload (show (peer.take 0).length < min k rows.length by
    rw [full,List.take_zero]; decide)
  have wrote : (true,va) ∈ peer.take n := by
    apply Classical.byContradiction
    intro absent
    have same := congrFun hidden va
    apply diff
    change probe 0 va = probe 1 va
    simpa only [after,ite_eq_right absent] using same
  have whole := List.take_subset n peer wrote
  rw [flat] at whole
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp whole
  have bit : row.2.2 = true := (Prod.mk.inj eq).1
  obtain ⟨_,wr,rfl,key⟩ :=
    (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 row mem
  change wr = true at bit
  subst wr
  exact key

end IsaWitness.Chip.GB10
end
