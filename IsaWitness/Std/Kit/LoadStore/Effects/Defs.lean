/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.WbDecode
public import IsaWitness.Std.Kit.BtiEffects

public section

/-! # LOAD/STORE kit: effects

The `FormEffects` facts of the kit's programs: they write the general registers, `SP_EL0` (writeback) and the SPE
sample; call the memory read and write and the SP alignment fault (and, with FEAT_BTI, the branch-target exception);
draw at the access-descriptor site (769), the UNKNOWN site (6) and the writeback-overlap sites (1208, 1209). The
execute programs never `raise`; the decode's overlap choice does (UNDEF, NOP). `EodEffects.effects` is the
`FormEffects` of an `EodCases` specification. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.Std.Mem
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

@[expose]
def ldstWrites : List Loc := allGprs ++ spFp ++ speFp

@[expose]
def ldstCalls : List CallKind := [.read, .write, .spAlignmentFault, .branchTargetException]

@[expose]
def ldstChoices : List Nat := [769, 6, 1208, 1209]

/-- The list-valued effect facts of a program under the kit's lists. -/
structure Fx (p : Prog) : Prop where
  w : p.Writes ldstWrites
  c : p.Calls ldstCalls
  k : p.ChoiceSites ldstChoices

end

/-! ## Effects of `EodCases` specifications -/

namespace EodEffects

variable {F : Type}

/-- The `FormEffects` of an `EodCases` specification whose decode programs satisfy `Fx`. It may raise. -/
@[expose]
noncomputable def effects {f : Form} (D : Bool → F → Prog) (ks : List Nat) (ls : List Loc)
    (hD : ∀ b x, (D b x).Reads ls) (enc : F → BitVec 32) {em ei eo hidx hfl}
    (hfx : ∀ b x, Fx (D b x)) :
    FormEffects (EodCases.spec (f := f) D ks ls hD enc em ei eo hidx hfl) where
  writes := .bInt .SEE :: ldstWrites
  writes_ok := by
    intro c hc real _ x
    have hx := fun b => writes_mono (fun l hl => List.mem_cons_of_mem (Loc.bInt .SEE) hl) (hfx b x).w
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (see_in _) (bumps_writes ks (hx false))
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (see_in _) (bumps_writes ks (hx true))
    cases hc
  calls := ldstCalls
  calls_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_calls ks (hfx false x).c)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_calls ks (hfx true x).c)
    cases hc
  choices := ldstChoices
  choices_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_choices ks (hfx false x).k)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_choices ks (hfx true x).k)
    cases hc
  raises := true
  raises_ok := fun h => by cases h

end EodEffects

end IsaWitness.Std.LdstKit
