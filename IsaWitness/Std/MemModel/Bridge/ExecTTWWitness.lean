/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecVal

/-! A descriptor write setting bit 10 and an adjacent explicit read.
The controls move the read back one byte or put it before the write. -/
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1
namespace IsaWitness.Std.MemModel.Bridge.WitnessTTW
open Thread
set_option autoImplicit false

def afWrite : Sail.ConcurrencyInterfaceV1.Event :=
  .memWrite 0x100 8 none (.AK_ttw ()) (some 0x443#64) none

def readAt (a : Nat) : Sail.ConcurrencyInterfaceV1.Event :=
  .memRead a 1 none (.AK_explicit ⟨.AV_plain, .AS_normal⟩) false

/-- The descriptor's second byte initially has bit 2 clear. -/
def initial : Std.ExtHashMap Nat (BitVec 8) :=
  (writeList 0x100 8 0x43#64).foldl (fun m p => m.insert p.1 p.2)
    (∅ : Std.ExtHashMap Nat (BitVec 8))

theorem sets_af :
    initial.get? 0x101 = some 0#8 ∧
    (applyEvent initial afWrite).get? 0x101 = some 4#8 := by
  simp [initial, afWrite, applyEvent, writeList, List.ofFn_succ, Std.ExtHashMap.getElem_insert]

def log := [afWrite, readAt 0x108]

theorem adjacent : CoveredTTW armCls log := by
  simp [CoveredTTW, log, Covered, afWrite, readAt, armCls, Touches]
  omega

theorem strict : ¬ (∀ e ∈ log, Covered armCls e) := by
  simp [log, Covered, afWrite, armCls]

theorem inRange : ∀ e ∈ log, InRange e := by
  simp [log, afWrite, readAt, InRange]

theorem overlap : ¬ CoveredTTW armCls [afWrite, readAt 0x107] := by
  intro h
  have bad := h afWrite (by simp)
  simp only [afWrite, Covered, armCls, Option.isSome_none, Bool.false_eq_true, false_or] at bad
  exact bad 0x107 (by decide) (by decide) (readAt 0x107) (by simp)
    (by simp [Touches, readAt, armCls])

theorem earlier_overlap : ¬ CoveredTTW armCls [readAt 0x100, afWrite] := by
  intro h
  have bad := h afWrite (by simp)
  simp only [afWrite, Covered, armCls, Option.isSome_none, Bool.false_eq_true, false_or] at bad
  exact bad 0x100 (by decide) (by decide) (readAt 0x100) (by simp)
    (by simp [Touches, readAt, armCls])

theorem length (m : Std.ExtHashMap Nat (BitVec 8)) :
    (bytesOfLog armCls log m 0 0).length = 1 := rfl

/-- The projection contains one real byte event. Its value comes from
the original memory, since the table update stops just before it. -/
theorem read_value (m : Std.ExtHashMap Nat (BitVec 8)) :
    let i : Fin (bytesOfLog armCls log m 0 0).length := ⟨0, by rw [length]; decide⟩
    evVal (memFn m) (.inl i) = m.getD 0x108 0 ∧
      (bytesOfLog armCls log m 0 0)[i].val = m.getD 0x108 0 := by
  intro i
  have hv := exec_val_ttw log m adjacent inRange i
  have h : evVal (memFn m) (.inl i) = m.getD 0x108 0 := by
    rw [evVal_read _ i (by rfl)]
    rfl
  exact ⟨h, hv.symm.trans h⟩

end IsaWitness.Std.MemModel.Bridge.WitnessTTW
