/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLdpReadFactsDef
public import IsaWitness.Release.Export.TwoRunLdpHcallReady
public import IsaWitness.Release.Export.TwoRunDataBackedFrame
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Release.Export.TwoRunLeafUpdateView
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame

/-!
# `Release.TwoRun.LdpReadFacts`: frames of `LdpReadFacts` and the `LDP` rule's `hcall` from it

`LdpReadFacts pubMem x` is kept by an unchanged-registers-and-memory change (`choiceOcc`, tags,
events), any `SEE` write, an `X[d]` write with `d ≠ Rn` (the pair's VA is unchanged), and a
walk's leaf access-flag update (read access); the register-only changes and the leaf update need
`bigEndPre` (EL0 AArch64 little-endian data) for `DataMemoryBacked`. `ldpReadFacts_hcall` is
`ldp_hcall_of_ready` from the record.
-/

@[expose] public section
namespace IsaWitness.Release.TwoRun.LdpReadFacts
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun.LdpReadOk
open IsaWitness.Release.TwoRun.LdpScope IsaWitness.Release.TwoRun.DataBackedFrame
open IsaWitness.Release.TwoRun.LdpHcallReady
open IsaWitness.Forms.Impl.Forms IsaWitness.Std.LdstKit.BigEnd
set_option autoImplicit false

variable {pubMem : Nat → Prop} {x : LoadStore.LdpOffset.Fields}

/-- `bigEndPre` at an EL0 AArch64 user context. -/
theorem bigEndPre_of_userCtx {s : State} (h : Debug.UserCtx s) : bigEndPre s.regs :=
  ⟨h.el0, h.aarch64, h.noAArch32Above, h.aa64el0⟩

/-- The pair's VA is unchanged by an `X[d]` write to another register than the base. -/
theorem ldpVA_writeX64 (d : BitVec 5) (v : BitVec 64) (r : Regs) (hd : d ≠ x.Rn) :
    ldpVA x (AddSubShift.writeX64 d v r) = ldpVA x r := by
  have hdn : d.toNat ≠ x.Rn.toNat := fun e => hd (BitVec.eq_of_toNat_eq e)
  show AddSubShift.rd64 x.Rn _ + _ = AddSubShift.rd64 x.Rn r + _
  congr 1
  unfold AddSubShift.rd64 AddSubShift.writeX64
  split
  · rfl
  · split
    · rfl
    · simp only [Vector.getElem?_setIfInBounds_ne hdn]

end IsaWitness.Release.TwoRun.LdpReadFacts
