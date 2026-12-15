/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.CT0

/-!
# CT2.R0 – CT2.R4 Architectural Residue Ladder (D1640, Approved Ladder, [F])

Cumulative architectural residue grades reusing CT0's relation (`ofLocs pub pubMem`):
- `CT2_R0`: GPRs secret-independent at return (callee-saved restored; `x8/16/17/18`
  NOT excluded; declared secret return regs excluded).
- `CT2_R1`: `R0` + NZCV.
- `CT2_R2`: `R1` + every byte written during the run outside declared output
  regions is secret-independent at return or restored to entry value.
- `CT2_R3`: `R2` + V0-V31 (low 128 bits) + FPSR if FP/SIMD is on path.
- `CT2_R4`: `R3` + full SVE width (Z/P/FFR), or proved no SVE/SME on path.
Microarchitectural residue belongs to CT-T and is never claimed here.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- Declared ABI return/callee-saved policy for CT2 residue checks. -/
structure ResidueABI where
  calleeSaved : List Loc
  pubArgRegs : List Loc
  declSecretOutRegs : List Loc
  declSecretOutMem : Nat → Prop

/-- All architectural GPR locations whose return value must be secret-independent
    (all GPRs except `declSecretOutRegs`; `x8, x16, x17, x18` are NOT excluded). -/
def residueGprCheck (abi : ResidueABI) (allGprs : List Loc) : List Loc :=
  allGprs.filter fun l => decide (l ∉ abi.declSecretOutRegs)

/-- Physical byte `pa` was written during a run with observation trace `obs`. -/
def writtenPA (obs : TraceObs) (pa : Nat) : Prop :=
  ∃ c ∈ obs, ∃ e ∈ c.2, ∃ base n va k val tag,
    e = .memWrite base n va k val tag ∧ base ≤ pa ∧ pa < base + n

/-- **CT2.R0 (GPR Residue)**. -/
def CT2_R0 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI) (allGprs : List Loc) : Prop :=
  CT0Full step pub pubMem inv halted ∧
  (∀ n s t obs, inv s → RunToHalt step halted n s t obs →
    Agree abi.calleeSaved s.regs t.regs) ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
    Agree (residueGprCheck abi allGprs) t₁.regs t₂.regs)

/-- **CT2.R1 (R0 + NZCV Residue)**. -/
def CT2_R1 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI) (allGprs nzcvLocs : List Loc) : Prop :=
  CT2_R0 step pub pubMem inv halted abi allGprs ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
    Agree nzcvLocs t₁.regs t₂.regs)

/-- **CT2.R2 (R1 + Written Memory Residue)**. -/
def CT2_R2 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI) (allGprs nzcvLocs : List Loc) : Prop :=
  CT2_R1 step pub pubMem inv halted abi allGprs nzcvLocs ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
    ∀ pa, (writtenPA obs₁ pa ∨ writtenPA obs₂ pa) → ¬ abi.declSecretOutMem pa →
      t₁.mem.get? pa = t₂.mem.get? pa ∨
      (t₁.mem.get? pa = s₁.mem.get? pa ∧ t₂.mem.get? pa = s₂.mem.get? pa))

/-- **CT2.R3 (R2 + FP/SIMD Residue)**. -/
def CT2_R3 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI)
    (allGprs nzcvLocs fpSimdLocs : List Loc) (usesFpSimd : Prop) : Prop :=
  CT2_R2 step pub pubMem inv halted abi allGprs nzcvLocs ∧
  (usesFpSimd →
    ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
      Agree fpSimdLocs t₁.regs t₂.regs)

/-- **CT2.R4 (R3 + Full SVE Width or No-SVE/SME)**. -/
def CT2_R4 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI)
    (allGprs nzcvLocs fpSimdLocs sveLocs : List Loc)
    (usesFpSimd noSveSmeOnPath : Prop) : Prop :=
  CT2_R3 step pub pubMem inv halted abi allGprs nzcvLocs fpSimdLocs usesFpSimd ∧
  (noSveSmeOnPath ∨
    ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
      Agree sveLocs t₁.regs t₂.regs)

end IsaWitness.Std.Grades
