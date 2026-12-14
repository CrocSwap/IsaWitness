/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.SveV1.R
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import ArmFull

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false

/-- The eight delta rows all have empty reserved lists and no lower SEE bound. -/
structure Ready (k : DeltaKey) (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  seeLt : Register.SEE.get s.regs < k.desc.see
  noAArch32Above : featureAt s.regs .FEAT_AA32EL1 = false ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧ featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  census : CensusReady s.regs

/-- Open-key counterpart of FormData. No dummy legacy constructor or FP-only law flag. -/
structure Program (k : DeltaKey) where
  Fields : Type
  encode : Fields → BitVec 32
  cases : List (Case Fields)
  reads : List Loc
  writes : List Loc
  calls : List CallKind
  choices : List Nat
  raises : Bool
  raiseKinds : List RaiseKind
  invisible : List Nat

/-- Reconstruct fields and case once, before choosing a real carrier and PC. -/
def WordResult {k : DeltaKey} (p : Program k) (w : BitVec 32) (s : State) : Prop :=
  ∃ x, p.encode x = w ∧ (∀ y, p.encode y = w → y = x) ∧
    ∃ c ∈ p.cases, c.ctx.Holds s.regs ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc w : SailM Unit) s = (c.prog real x).run s

/-- The step supplier proves this for every covered case, including traps. -/
def Step {k : DeltaKey} (p : Program k) : Prop :=
  ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields) (pc : Int) (s : State),
    Ready k s → c.ctx.Holds s.regs →
      (__DecodeA64 (real := real) pc (p.encode x) : SailM Unit) s = (c.prog real x).run s

def retireEvent : SailM Unit := PMUEvent PMU_EVENT_INST_RETIRED

end IsaWitness.Std.SveV1
