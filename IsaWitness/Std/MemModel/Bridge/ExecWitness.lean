/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecSinglePE
public section
/-!
# B3 non-vacuity witness

A concrete Sail log: a 1-byte store (`STRB`) of `0xab` to `0x100`, then an 8-byte load (`LDR`)
of `0x100`. For every initial memory `m` and variant `v`, its candidate execution is well-formed
and a single-PE execution, the log satisfies the premises of `exec_val`, and the load's 8 byte
events read: byte `0x100` from the store (value `0xab`), and bytes `0x101..0x107` from the
initial writes (values of `m`). So the B3 statements constrain a run with a mixed-size
store-to-load forward.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace IsaWitness.Std.MemModel.Bridge.Witness
set_option autoImplicit false
open IsaWitness.Std.MemModel Thread

/-- `STRB` of `0xab` to `0x100`, then `LDR` of 8 bytes from `0x100`. -/
@[expose] def log : List Sail.ConcurrencyInterfaceV1.Event :=
  [.memWrite 0x100 1 none (.AK_explicit ⟨.AV_plain, .AS_normal⟩) (some 0xab#8) none,
   .memRead 0x100 8 none (.AK_explicit ⟨.AV_plain, .AS_normal⟩) false]

variable (m : Std.ExtHashMap Nat (BitVec 8))

/-- The candidate execution of `log` run from `m`. -/
abbrev ex := toExec (bytesOfLog armCls log m 0 0) (memFn m)

theorem length : (bytesOfLog armCls log m 0 0).length = 9 := rfl

theorem wellFormed (v : Variant) : (ex m).WellFormed v :=
  toExec_wellFormed v _

theorem singlePE (v : Variant) : Nonempty (SinglePE.SinglePEExec v (ex m)) :=
  ⟨toExec_singlePE v _⟩

theorem covered : ∀ e ∈ log, Covered armCls e := by
  intro e he; simp only [log, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [Covered, armCls]

theorem inRange : ∀ e ∈ log, InRange e := by
  intro e he; simp only [log, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [InRange]

/-- The load's first byte reads from the store. -/
theorem rf_store : (ex m).rf (.inl ⟨0, by rw [length]; decide⟩)
    (.inl ⟨1, by rw [length]; decide⟩) :=
  ⟨_, rfl, rfl, rfl⟩

/-- The load's second byte reads from the initial write of `0x101`. -/
theorem rf_init : (ex m).rf (.inr 0x101#64) (.inl ⟨2, by rw [length]; decide⟩) :=
  ⟨_, rfl, rfl, rfl⟩

/-- The read values: `0xab` forwarded from the store, and `m`'s byte at `0x101`. -/
theorem val_store : evVal (memFn m)
    (.inl ⟨1, by rw [length]; decide⟩ : BEv (bytesOfLog armCls log m 0 0)) = 0xab#8 :=
  rfl

theorem val_init : evVal (memFn m)
    (.inl ⟨2, by rw [length]; decide⟩ : BEv (bytesOfLog armCls log m 0 0)) = m.getD 0x101 0 :=
  rfl

end IsaWitness.Std.MemModel.Bridge.Witness
