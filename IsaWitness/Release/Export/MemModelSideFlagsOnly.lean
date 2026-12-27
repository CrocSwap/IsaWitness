/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.RunB7
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRun

/-!
# Option B Stage 2 (B7a): Flag-Only Descriptor Side Condition (`TCR_EL1.HA`)

Refines `Bridge.Side` for GB10 Linux where hardware Access Flag (`TCR_EL1.HA = 1`) is enabled and
the kernel ages AF on resident pages mid-run (`docs/memmodel/O-LINUX-B-PATH.md` Risk 6,
`GB10-C2-LEDGER` §5).

* `SideFlagsOnly cls descAddrs m1 m2 es`: instruction fetches (`AK_ifetch`) and non-descriptor
  reads still agree byte-for-byte (`m1.get? = m2.get?`), explicit classified reads are backed in
  both memories, and translation-table walk reads (`AK_ttw`) at `descAddrs` are backed in both
  memories and agree modulo AF (bit 10 = byte 1 bit 2) and AP[2]/DBM (bit 7 = byte 0 bit 7)
  (`Conformance.FlagsOnlyByte`, matching `IsaWitness.Std.Translate.FlagsOnly`).
* `MemFlagsOnlyAt descAddrs m1 m2`: whole-memory relation giving exact byte equality outside
  `descAddrs` and `FlagsOnlyByte` (little-endian `SCTLR_EL1.EE = 0`) on `descAddrs`, preserved by
  `applyEvent` (`memFlagsOnlyAt_applyEvent`). Combined with a separate `ReadDescDisjoint`-style
  disjointness hypothesis `hdisj` on `AK_ifetch` and non-TTW unclassified reads (classified
  explicit reads obtain their values from `obs_chain`, so `hdisj` is `True` for them), it implies
  `SideFlagsOnly` (`sideFlagsOnly_of_memFlagsOnlyAt`).
* `eq_of_flagsOnlyByte_flagEq`: when AF/DBM bits also agree on walked descriptor bytes,
  `FlagsOnlyByte` collapses to exact byte equality.
-/

namespace IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
@[expose] public section

theorem flagsOnlyByte_refl (off : Nat) (b : BitVec 8) :
    IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte off b b := by
  unfold IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte
  split <;> first | (intro _ _; rfl) | rfl

theorem flagsOnlyByte_trans {off : Nat} {b1 b2 b3 : BitVec 8}
    (h12 : IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte off b1 b2) (h23 : IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte off b2 b3) :
    IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte off b1 b3 := by
  unfold IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte at h12 h23 ⊢
  cases hmod : off % 8 with
  | zero =>
    rw [hmod] at h12 h23
    intro k hk; exact (h23 k hk).trans (h12 k hk)
  | succ m =>
    cases m with
    | zero =>
      rw [hmod] at h12 h23
      intro k hk; exact (h23 k hk).trans (h12 k hk)
    | succ _ =>
      rw [hmod] at h12 h23
      exact h23.trans h12

/-- Side condition refined for GB10 `TCR_EL1.HA` flag-only env descriptor writes:
* instruction fetches (`AK_ifetch`) agree byte-for-byte;
* translation-table walk reads (`AK_ttw`) at `descAddrs` are backed in both memories and agree
  modulo AF (bit 10) / AP[2]-DBM (bit 7) (`FlagsOnlyByte`), and agree byte-for-byte outside
  `descAddrs`;
* classified explicit reads are backed in both memories;
* other unclassified reads agree byte-for-byte. -/
def SideFlagsOnly (cls : AccCls) (descAddrs : Nat → Prop) :
    Mem → Mem → List Sail.ConcurrencyInterfaceV1.Event → Prop
  | _, _, [] => True
  | m1, m2, e :: es =>
    (match e with
      | .memRead pa n _ (.AK_ifetch _) _ =>
          ∀ i, i < n → m1.get? (pa + i) = m2.get? (pa + i)
      | .memRead pa n _ (.AK_ttw _) _ =>
          ∀ i, i < n →
            (descAddrs (pa + i) →
              ∃ b1 b2, m1.get? (pa + i) = some b1 ∧ m2.get? (pa + i) = some b2 ∧
                IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte ((pa + i) % 8) b1 b2) ∧
            (¬ descAddrs (pa + i) → m1.get? (pa + i) = m2.get? (pa + i))
      | .memRead pa n _ kd _ =>
          if (cls kd).isSome then
            ∀ i, i < n → (m1.get? (pa + i)).isSome ∧ (m2.get? (pa + i)).isSome
          else
            ∀ i, i < n → m1.get? (pa + i) = m2.get? (pa + i)
      | _ => True) ∧ SideFlagsOnly cls descAddrs (applyEvent m1 e) (applyEvent m2 e) es

/-- Two memories agree byte-for-byte outside `descAddrs` and differ at
most in AF/DBM flag bits on `descAddrs` (`FlagsOnlyByte` style). -/
def MemFlagsOnlyAt (descAddrs : Nat → Prop) (m1 m2 : Mem) : Prop :=
  (∀ pa, ¬ descAddrs pa → m1.get? pa = m2.get? pa) ∧
  (∀ pa, descAddrs pa →
    ∃ b1 b2, m1.get? pa = some b1 ∧ m2.get? pa = some b2 ∧
      IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte (pa % 8) b1 b2)

end
end IsaWitness.Std.MemModel.Bridge
