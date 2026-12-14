/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorCallsDefs
public import IsaWitness.Cycle.Proof.L6.L5B.SimpleErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5B.MemErrorCalls

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `SysErrorCalls` — PAC/profile/dsb/undef/debug call families (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

def auxCensusCallKinds : List CallKind :=
  [.pac, .profile, .debug, .failDsbTransaction, .softwareBreakpoint, .undefinedFault]

def censusCallKinds : List CallKind :=
  simpleErrorKinds ++ memCallKinds ++ auxCensusCallKinds

theorem censusErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop}
    (hSimple : ErrorCalls @Q E W simpleErrorKinds r @term)
    (hMem : ErrorCalls @Q E W memCallKinds r @term)
    (hAux : ErrorCalls @Q E W auxCensusCallKinds r @term) :
    ErrorCalls @Q E W censusCallKinds r @term :=
  fun a u hm hi hq => ErrorCalls.append (ErrorCalls.append hSimple hMem) hAux a u hm hi hq

theorem auxCensusCallKinds_not_excluded :
    ∀ k ∈ auxCensusCallKinds, k ∉ censusExcludedCalls := by
  intro k hk hbad
  simp only [auxCensusCallKinds, censusExcludedCalls, List.mem_cons, List.not_mem_nil,
    or_false] at hk hbad
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hbad

end IsaWitness.Cycle.Proof.L6.L5B
