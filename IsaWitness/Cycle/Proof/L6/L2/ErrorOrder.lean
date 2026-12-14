/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Routes
public import IsaWitness.Cycle.Proof.L6.L2.ReturnsOfNil

/-!
# L6 Lane L2 (M9 ErrorCallRoutes): `ErrorOrder` (D1043, v10 `Cycle.Proof.ErrorOrder`)

Proves `see_disjoint_projection` and `ErrorOrder.quiet` against `ErrorOrder` from
`IsaWitness.Cycle.Interface.L6Routes`.
-/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L2
set_option autoImplicit false

/-- User-visible projection locations (matches `UserView.userLocs` in `Liftable.Defs`). -/
def errorOrderUserLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++
  [.nzcv, .field .SP_EL0, .field .«_PC», .pstate .EL, .field .FPCR, .field .FPSR,
   .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0,
   .bBitVec_64 .ELR_EL1, .bBitVec_64 .ELR_EL2, .bBitVec_64 .ELR_EL3,
   .bBitVec_64 .SPSR_EL1, .bBitVec_64 .SPSR_EL2, .bBitVec_64 .SPSR_EL3]

theorem see_disjoint_projection :
    ∀ r ∈ IsaWitness.Std.Exception.Iesb.entryReadLocs ++ errorOrderUserLocs,
      ∀ l ∈ ([.bInt .SEE] : Footprint),
      UserView.LocAlg.overlap r l = false := by
  unfold IsaWitness.Std.Exception.Iesb.entryReadLocs errorOrderUserLocs
  decide +kernel

theorem ErrorOrder.quiet {p : Prog} (h : ErrorOrder p) (safe : p.DrawsSafe) :
    Prog.ErrorQuiet (IsaWitness.Std.Exception.Iesb.entryReadLocs ++ errorOrderUserLocs)
      @PartTakenTerm p := by
  induction p with
  | done | raise => exact True.intro
  | setRegs g fp k ih =>
    simp only [ErrorOrder] at h
    simp only [Prog.ErrorQuiet]
    rcases h with ⟨rfl, h⟩ | ⟨hc, hr⟩
    · exact .inl ⟨see_disjoint_projection, ih h safe⟩
    · exact .inr (Prog.returns_of_nil hc hr safe)
  | bump _ _ ih | skip _ _ ih => exact ih h safe
  | peek _ _ ih => exact fun v => ih v (h v) (safe v)
  | choose _ _ _ ih =>
    simp only [ErrorOrder] at h
    simp only [Prog.DrawsSafe] at safe
    exact fun v => ih v (h v) (safe.2 v)
  | test _ _ _ it ie =>
    simp only [ErrorOrder] at h
    simp only [Prog.DrawsSafe] at safe
    exact And.intro (it h.1 safe.1) (ie h.2 safe.2)
  | call _ _ ih =>
    simp only [ErrorOrder] at h
    simp only [Prog.ErrorQuiet]
    rcases h with ⟨nt, h⟩ | ⟨tr, h⟩
    · exact .inl ⟨nt, fun v => ih v (h v) (safe v)⟩
    · exact .inr ⟨tr, fun v => Prog.returns_of_nil (h v).1 (h v).2 (safe v)⟩

end IsaWitness.Cycle.Proof.L6.L2
