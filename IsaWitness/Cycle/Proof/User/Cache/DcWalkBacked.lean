/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.Cycle.Proof.User.Translation.CallBacking

@[expose] public noncomputable section

/-! # User Lane L3B (`M7`): `DcWalkBacked` — MMIO-free cache walk (Row 151) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Model

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

private theorem dcKind_nonfetch {acc : AccessDescriptor} (hk : DcKind acc) :
    (accessOf acc true).fetch = false := by
  unfold accessOf
  rcases hk.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl

/-- **D1167 `DcWalkBacked` (Row 151)**: any cache translation walk at a state `t` reached via
`ExecInvW W s t` from `DataMemoryBacked s` whose logged reads lie in the abstract `translate`
reads is backed in RAM and strictly MMIO-free (outside GIC and UART). -/
theorem cache_walk_backed
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {W : Footprint} {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (ram : DataMemoryBacked s) (inv : ExecInvW W s t)
    (hcfg : cfgAt t va = some c) (hk : DcKind acc) {es : List Event}
    (hLog : ∀ e ∈ es, ∀ pa n v k tag, e = .memRead pa n v k tag →
      pa ∈ (translate c (memOf t) (accessOf acc true) va).reads)
    {e : Event} (he : e ∈ es) {pa n : Nat} {v : Option Nat} {k : Access_kind Arch.arch_ak}
    {tag : Bool} (hq : e = .memRead pa n v k tag) (i : Nat) (hi : i < 8) :
    (t.mem.get? (pa + i)).isSome ∧ (pa + i) >>> 16 ≠ GIC_BASE.toNat ∧
      (pa + i) >>> 16 ≠ UART_BASE.toNat := by
  have ramT : DataMemoryBacked t :=
    IsaWitness.Cycle.Proof.User.Translation.data_backed_at_call ram inv
  have hb := ramT.walkBacked va c hcfg (accessOf acc true) (dcKind_nonfetch hk)
    pa (hLog e he pa n v k tag hq) i hi
  have hmmio := Bool.or_eq_false_iff.mp hb.2
  exact ⟨hb.1, beq_eq_false_iff_ne.mp hmmio.1, beq_eq_false_iff_ne.mp hmmio.2⟩

end IsaWitness.Cycle.Proof.User.Cache
