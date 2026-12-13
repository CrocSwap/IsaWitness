/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreCompose

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Lift successful segment frames into a disjoint exception-entry footprint. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception

set_option autoImplicit false

/-- A segment frame, as a restore inside a larger disjoint footprint `F`. -/
theorem seg_restore {α : Type} (fp F : Footprint) (hp : fp.Pairwise (fun l l' =>
    overlap l l' = false))
    (hn : fp.Nodup) (hsub : fp ⊆ F) (hF : F.Pairwise Disj) {act : SailM α}
    (hfr : Preserves (fun s : State => fp.restore default s.regs) act) {a b : State} {x : α}
    (h : act a = .ok x b) : F.restore a.regs b.regs = a.regs := by
  have e := hfr a
  rw [h] at e
  exact restore_mono fp hn F hsub hF _ _ (restore_of_proj fp hp default a.regs b.regs e)

/-- A segment that keeps every register. -/
theorem seg_restore_regs {α : Type} (F : Footprint) {act : SailM α} (hfr : Preserves (fun s :
    State => s.regs) act) {a b : State} {x : α}
    (h : act a = .ok x b) : F.restore a.regs b.regs = a.regs := by
  have e := hfr a
  rw [h] at e
  simp only [stateOf] at e
  rw [e]
  exact restore_self F a.regs

/-- Copying a location covered by a disjoint footprint leaves its outside projection unchanged. -/
theorem restore_copy_mem {fp : Footprint} (hp : fp.Pairwise Disj) {l : Loc}
    (h : l ∈ fp) (source before after : Regs) :
    fp.restore source (l.copy before after) = fp.restore source after := by
  have hp' := List.perm_cons_erase h
  simp only [restore_perm hp' hp, restore_cons, copy_dst]

theorem write_b64_frame {fp : Footprint} (hp : fp.Pairwise Disj) (k : Bank_BitVec_64) (v : BitVec
    64)
    (hk : Loc.bBitVec_64 k ∈ fp) :
    Preserves (fun s : State => fp.restore default s.regs)
      (writeReg (Regs.ref_BitVec_64 k) v : SailM Unit) := by
  intro s
  exact restore_copy_mem hp hk default { s.regs with bank_BitVec_64 := fun _ => v } s.regs

/-- A frame for a smaller footprint gives a projection frame for a larger disjoint footprint. -/
theorem preserves_restore_mono {α : Type} {act : SailM α} {fp F : Footprint}
    (hp : fp.Pairwise (fun l l' => overlap l l' = false)) (hn : fp.Nodup)
    (hsub : fp ⊆ F) (hF : F.Pairwise Disj)
    (hf : Preserves (fun s : State => fp.restore default s.regs) act) :
    Preserves (fun s : State => F.restore default s.regs) act := by
  intro s
  let r := (stateOf (act s)).regs
  have h := restore_mono fp hn F hsub hF s.regs r (restore_of_proj fp hp default s.regs r (hf s))
  change F.restore default r = F.restore default s.regs
  rw [← restore_restore F (pairwise_overlap_of_disj hF) default s.regs r, h]

end IsaWitness.Std.Exception
