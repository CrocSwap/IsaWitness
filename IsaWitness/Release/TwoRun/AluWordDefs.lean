/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs

@[expose] public section
namespace IsaWitness.Release.TwoRun.AluWord
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The closure record of an ALU word with destination `d` (single-run, relative; no pairs). -/
structure AluStepInv (I : State → Prop) (d : BitVec 5) : Prop where
  occ : SInvOccIndep I
  see : ∀ (v : Int) (s : State), I s → I { s with regs := Register.SEE.set v s.regs }
  wx : ∀ (v : BitVec 64) (s : State), I s →
    I { s with regs := IsaWitness.Std.Forms.AddSubShift.writeX64 d v s.regs }
  user : ∀ s, I s → Debug.UserCtx s
  off : ∀ s, I s → Debug.Off s
  btype : ∀ s, I s → s.regs.PSTATE.BTYPE = 0#2
  impl : ∀ s, I s → ImplementationParametersWellFormed s.regs
  census : ∀ s, I s → CensusReady s.regs

/-- The readiness base: exactly the record's per-state facts. -/
def AluBase (s : State) : Prop :=
  Debug.UserCtx s ∧ Debug.Off s ∧ s.regs.PSTATE.BTYPE = 0#2 ∧
    ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs

end IsaWitness.Release.TwoRun.AluWord
