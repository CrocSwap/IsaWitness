/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BranchProfile
public import IsaWitness.ModelIface.Step.Export.TwoRunProfileOff
public import IsaWitness.Release.TwoRun.CyclePubEnd
public import IsaWitness.Forms.Branch.Table0

/-!
# `Release.TwoRun.RetOffDefs`: RET's two-run rule with profiling off (lane M3, D1960/D1967)

Definitions for `Release.TwoRun.RetOff`.
* `BranchProf c`: `c` is a branch profiling call (`SPEBranch` or `BRBEBranch`), the only
  profiling calls of the branch programs.
* `BranchProfilePair er L`: the two-run fact for exactly these calls (implied by
  `Forms.TwoRun.ProfilePair`, which covers every profiling call).
* `QuietPB`: `Forms.TwoRun.QuietP` with its profiling calls restricted to `BranchProf`.
* `cyclePubP`: `cyclePubE` plus the SPE control registers outside it (`speReads` and `PMSIDR_EL1`
  public: configuration, no data).
* `ProfOffInv`: `ProfInv` (BTYPE clear, no GCS) and `ProfOffR` (SPE and BRBE off at EL0, as a
  register predicate), RET's label invariant without a profiling premise.
-/

@[expose] public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun.ProfileOff
set_option autoImplicit false

/-- `c` is a branch profiling call (Boolean test). -/
def isBranchProf : {α : Type} → Call α → Bool
  | _, .profile (.speBranch ..) => true
  | _, .profile (.brbeBranch ..) => true
  | _, _ => false

/-- A branch profiling call. -/
def BranchProf {α : Type} (c : Call α) : Prop := isBranchProf c = true

/-- Two-run fact for the branch profiling calls at `L`. -/
def BranchProfilePair (er : Event → Event) (L : Lab) : Prop :=
  ∀ {α : Type} (c : Call α), BranchProf c → PairM er L L L Eq c.run c.run

/-- `QuietP` with the profiling calls restricted to the branch calls (`BranchProf`). -/
inductive QuietPB (I : Regs → Prop) : Prog → Prop where
  | done : QuietPB I .done
  | setRegs {g fp k} : QuietPB I k → QuietPB I (.setRegs g fp k)
  | bump {site k} : QuietPB I k → QuietPB I (.bump site k)
  | skip {ks k} : QuietPB I k → QuietPB I (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, QuietPB I (k v)) → QuietPB I (.peek f k)
  | test {c t e} : QuietPB I t → QuietPB I e → QuietPB I (.test c t e)
  | testF {c t e} : (∀ s : State, I s.regs → c s = false) → QuietPB I e →
      QuietPB I (.test c t e)
  | testT {c t e} : (∀ s : State, I s.regs → c s = true) → QuietPB I t →
      QuietPB I (.test c t e)
  | raise {e} : QuietPB I (.raise e)
  | chooseBits {site n k} : (∀ v, QuietPB I (k v)) → QuietPB I (.choose site (.bits n) k)
  | profile {α} {c : State → Call α} {k} : (∀ s, BranchProf (c s)) →
      (∀ v, QuietPB I (k v)) → QuietPB I (.call c k)

/-- RET's write set without `PSTATE.EL` (RET's programs never write it, `retWritesP_ok`). -/
noncomputable def retWritesP : List Loc :=
  IsaWitness.Forms.Impl.Forms.Branch.RET.data.writes.filter (· != .pstate .EL)

/-- RET's label invariant with profiling off. -/
def ProfOffInv (r : Regs) : Prop := ProfInv r ∧ ProfOffR r

/-- The SPE controls `cyclePubE` lacks. -/
def profPubLocs : List Loc :=
  [.bBitVec_64 .MDCR_EL3, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMBSR_EL1,
   .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2, .bBitVec_64 .PMSIDR_EL1]

/-- `cyclePubE` plus `profPubLocs`. -/
noncomputable def cyclePubP : List Loc := cyclePubE ++ profPubLocs

end IsaWitness.Release.TwoRun
