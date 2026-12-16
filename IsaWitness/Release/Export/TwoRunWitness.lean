/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunBranchBr
public import IsaWitness.Release.Export.TwoRunAddSubImmBr

/-!
# `Release.Export.TwoRunWitness`: the rules' premises are satisfiable (D1634)

Premise-free instances of the two-run rules at a concrete policy, showing the premises are not
vacuous. `witnessPubB` is the configuration registers `UserReady` reads (`readyLocs`) plus the
locations B reads; it contains no general-purpose register (`witnessPubB_no_gpr`), so every GPR,
and every memory byte outside `pubMem`, may hold a secret. `b_twoRunBr_witness` is the full Grades
contract for B at that policy with no hypothesis left. `ReadyPub` is discharged for every form by
`Forms.TwoRun.readyPub`.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace IsaWitness.Release.Export.TwoRunWitness
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.TwoRunBranchBr
set_option autoImplicit false

-- `ReadyPub` for every form, from public configuration registers.
export IsaWitness.Forms.TwoRun (readyLocs readyPub)

/-- The witness policy for B: the configuration registers and B's read set. -/
@[expose] noncomputable def witnessPubB : List Loc := readyLocs ++ Forms.Branch.B.data.reads

/-- No general-purpose register is public in the witness policy. -/
theorem witnessPubB_no_gpr : ∀ i : Fin 31, Loc.gpr i ∉ witnessPubB := by decide

/-- B at the witness policy: `TwoRunStepFullP` with no hypothesis. -/
theorem b_twoRunBr_witness (pubMem : Nat → Prop) (real : Type) [SailReal real]
    (x : Forms.Branch.B.data.Fields) (pc : Int) :
    TwoRunStepFullP (fun s t => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
          .ok () t)
      witnessPubB pubMem witnessPubB pubMem (fun s => BrInv s.regs) :=
  b_twoRunBr witnessPubB pubMem (by decide) (by decide) (by decide) real pc
    (fun _ hl => List.mem_append_right _ hl)
    (readyPub _ (fun _ hl => List.mem_append_left _ hl)) x

end IsaWitness.Release.Export.TwoRunWitness
