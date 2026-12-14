/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate

@[expose] public noncomputable section

/-! # L6 Lane L3B (`M7`): `DcWalkBacked` — MMIO-free cache walk from `DcScope` (Row 151) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Cycle.Proof.L6.L3B
set_option autoImplicit false

/-- Any cache translation walk whose logged reads lie in the abstract `translate` reads of
`DcScope s va acc c` is backed in memory and strictly MMIO-free (outside GIC and UART). -/
theorem cache_walk_backed {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : DcScope s va acc c) {es : List Event}
    (hLog : ∀ e ∈ es, ∀ pa n v k tag, e = .memRead pa n v k tag →
      pa ∈ (translate c (memOf s) (accessOf acc true) va).reads)
    {e : Event} (he : e ∈ es) {pa n : Nat} {v : Option Nat} {k : Access_kind Arch.arch_ak}
    {tag : Bool} (hq : e = .memRead pa n v k tag) (i : Nat) (hi : i < 8) :
    (s.mem.get? (pa + i)).isSome ∧ (pa + i) >>> 16 ≠ GIC_BASE.toNat ∧
      (pa + i) >>> 16 ≠ UART_BASE.toNat :=
  scope.descMem pa (hLog e he pa n v k tag hq) i hi

/-- Byte 0: every logged walk read address is outside GIC (`>>> 16 ≠ GIC_BASE`). -/
theorem cache_walk_no_gic {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : DcScope s va acc c) {es : List Event}
    (hLog : ∀ e ∈ es, ∀ pa n v k tag, e = .memRead pa n v k tag →
      pa ∈ (translate c (memOf s) (accessOf acc true) va).reads)
    {e : Event} (he : e ∈ es) {pa n : Nat} {v : Option Nat} {k : Access_kind Arch.arch_ak}
    {tag : Bool} (hq : e = .memRead pa n v k tag) :
    pa >>> 16 ≠ GIC_BASE.toNat := by
  have hb := cache_walk_backed scope hLog he hq 0 (by decide)
  simpa using hb.2.1

end IsaWitness.Cycle.Proof.L6.L3B
