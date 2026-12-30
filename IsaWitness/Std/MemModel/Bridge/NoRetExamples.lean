/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Exec
public import IsaWitness.Std.MemModel.Cat.HwReqs
public section
/-!
# The `NoRet` mark of the bridge: which reads get it, and what it takes away

`not_expRNonNoRet`: a marked read is not in the source set of the `DMB LD` and `DSB LD` lines of
`aarch64hwreqs.cat` (`Cat.expRNonNoRet`), so these barriers do not order it.
The other theorems run `bytesOfLog` on one logged read of each access kind. The log distinguishes
`LDADD X5, XZR, [X3]` from `LDADD X5, X2, [X3]` by the atomic variety.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace IsaWitness.Std.MemModel.Bridge.NoRetExamples
set_option autoImplicit false
open IsaWitness.Std.MemModel Thread

/-- A marked read is not a source of the load-barrier order. -/
theorem not_expRNonNoRet {bs : List BAcc} (m0 : Addr → BitVec 8) (i : Fin bs.length)
    (h : bs[i].noRet = true) : ¬ Cat.expRNonNoRet (toExec bs m0) (.inl i) := by
  rintro (⟨_, hn⟩ | ⟨_, _, ⟨_, ⟨_, ⟨⟨_, ht⟩, _⟩⟩, _⟩, _⟩)
  · exact hn h
  · exact absurd ht Bool.false_ne_true

/-- One logged one-byte read of kind `k`. -/
@[expose] def rd (k : Explicit_access_kind) : List Sail.ConcurrencyInterfaceV1.Event :=
  [.memRead 0x100 1 none (.AK_explicit k) false]

variable (m : Std.ExtHashMap Nat (BitVec 8))

/-- A discarded result marks even an acquiring pair. -/
theorem atomic_marked (s : Access_strength) :
    (bytesOfLog armCls (rd ⟨.AV_atomic_rmw_noret, s⟩) m 0 0).map BAcc.noRet = [true] := rfl

/-- A returning atomic read stays unmarked even without acquire. -/
theorem returning_unmarked :
    (bytesOfLog armCls (rd ⟨.AV_atomic_rmw, .AS_normal⟩) m 0 0).map BAcc.noRet = [false] := rfl

/-- `LDADDA`, `SWPAL`, `CASA` with a result register: acquire, not marked. -/
theorem atomic_acquire_not_marked :
    (bytesOfLog armCls (rd ⟨.AV_atomic_rmw, .AS_rel_or_acq⟩) m 0 0).map BAcc.noRet = [false] :=
  rfl

/-- `LDXR`: not marked. -/
theorem exclusive_not_marked :
    (bytesOfLog armCls (rd ⟨.AV_exclusive, .AS_normal⟩) m 0 0).map BAcc.noRet = [false] := rfl

/-- `LDR`: not marked. -/
theorem plain_not_marked :
    (bytesOfLog armCls (rd ⟨.AV_plain, .AS_normal⟩) m 0 0).map BAcc.noRet = [false] := rfl

/-- Every byte with the new mark also has the mark of the older rule, which marked each atomic read
that is not acquire, or it is an acquire read. `CASPA X30, XZR, X2, X3, [X4]` is of the second kind:
one of its two result registers is 31, and a pair keeps its acquire. -/
theorem noRet_old_or_acquire {w : Bool} {l : List (Nat × BitVec 8)} {k : Explicit_access_kind}
    {acc inst : Nat} {b : BAcc} (hb : b ∈ bytesOfAccess w l k acc inst) (h : b.noRet = true) :
    (b.atomic && !b.isWrite && !b.acq) = true ∨ (b.isWrite = false ∧ b.acq = true) := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hb
  obtain ⟨va, st⟩ := k
  cases w <;> cases va <;> cases st <;>
    first
      | exact Or.inl rfl
      | exact Or.inr ⟨rfl, rfl⟩
      | exact absurd h Bool.false_ne_true

end IsaWitness.Std.MemModel.Bridge.NoRetExamples
