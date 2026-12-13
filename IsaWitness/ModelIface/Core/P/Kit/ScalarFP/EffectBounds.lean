/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.ScalarFP.EffectBounds.Defs
import IsaWitness.ModelIface.Core.P.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public noncomputable section

/-! Compositional write, call and draw-site bounds for scalar FP control programs. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

namespace ProgramEffects

variable {ws : List Loc} {cs : List CallKind} {ks : List Nat}

theorem done : ProgramEffects ws cs ks .done := ⟨.done, .done, .done⟩

theorem raise (e : State → exception) : ProgramEffects ws cs ks (.raise e) := ⟨.raise, .raise,
    .raise⟩

theorem setRegs {g fp k} (members : ∀ l ∈ fp, l ∈ ws) (tail : ProgramEffects ws cs ks k) :
    ProgramEffects ws cs ks (.setRegs g fp k) :=
  ⟨.setRegs members tail.writes, .setRegs tail.calls, .setRegs tail.choices⟩

theorem bump {site k} (tail : ProgramEffects ws cs ks k) : ProgramEffects ws cs ks (.bump site k) :=
  ⟨.bump tail.writes, .bump tail.calls, .bump tail.choices⟩

theorem bumps (sites : List Nat) {k : Prog} (tail : ProgramEffects ws cs ks k) :
    ProgramEffects ws cs ks (BtiStep.bumps sites k) := by
  induction sites with
  | nil => exact tail
  | cons site sites ih => exact bump ih

theorem peek {α : Type} {read : Regs → α} {k : α → Prog}
    (tail : ∀ a, ProgramEffects ws cs ks (k a)) : ProgramEffects ws cs ks (.peek read k) :=
  ⟨.peek fun a => (tail a).writes, .peek fun a => (tail a).calls, .peek fun a => (tail a).choices⟩

theorem choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (siteIncluded : site ∈ ks) (tail : ∀ a, ProgramEffects ws cs ks (k a)) :
    ProgramEffects ws cs ks (.choose site u k) :=
  ⟨.choose fun a => (tail a).writes, .choose fun a => (tail a).calls,
    .choose siteIncluded fun a => (tail a).choices⟩

theorem test {c t e} (yes : ProgramEffects ws cs ks t) (no : ProgramEffects ws cs ks e) :
    ProgramEffects ws cs ks (.test c t e) :=
  ⟨.test yes.writes no.writes, .test yes.calls no.calls, .test yes.choices no.choices⟩

theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (kindIncluded : ∀ s, (c s).kind ∈ cs) (tail : ∀ a, ProgramEffects ws cs ks (k a)) :
    ProgramEffects ws cs ks (.call c k) :=
  ⟨.call fun a => (tail a).writes, .call kindIncluded fun a => (tail a).calls,
    .call fun a => (tail a).choices⟩

theorem askEL2 {k : Bool → Prog} (tail : ∀ enabled, ProgramEffects ws cs ks (k enabled)) :
    ProgramEffects ws cs ks (SimdAccess.askEL2 k) := by
  unfold SimdAccess.askEL2
  exact test (test (bump (test (tail true) (test (bumps _ (test (tail true) (tail false))) (tail
      false))))
    (tail true)) (tail false)

theorem askHost {k : Bool → Prog} (tail : ∀ host, ProgramEffects ws cs ks (k host)) :
    ProgramEffects ws cs ks (SimdAccess.askHost k) := by
  have el2 : ProgramEffects ws cs ks (SimdAccess.askEL2 fun enabled =>
        if enabled then testRegs hostBits (k true) (k false) else k false) := by
    apply askEL2
    intro enabled
    cases enabled
    · exact tail false
    · exact test (tail true) (tail false)
  unfold SimdAccess.askHost
  exact test (test (bump (bumps _ el2)) (bumps _ el2)) (tail false)

theorem askFullA64 {k : Bool → Prog} (tail : ∀ full, ProgramEffects ws cs ks (k full)) :
    ProgramEffects ws cs ks (SimdAccess.askFullA64 k) := by
  let check3 := testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)
  have el3 : ProgramEffects ws cs ks check3 := test (tail true) (tail false)
  let check2 := SimdAccess.askEL2 fun enabled =>
    if enabled then testRegs fullA64El2 check3 (k false) else check3
  have el2 : ProgramEffects ws cs ks check2 := by
    apply askEL2
    intro enabled
    cases enabled
    · exact el3
    · exact test el3 (tail false)
  unfold SimdAccess.askFullA64
  refine test (askHost fun host => ?_) (tail false)
  cases host
  · exact test el2 (tail false)
  · exact el2

theorem checkFpen {k : Prog} (access : CallKind.fpAccessTrap ∈ cs)
    (tail : ProgramEffects ws cs ks k) : ProgramEffects ws cs ks (SimdAccess.checkFpen k) := by
  have trap (el : BitVec 2) : ProgramEffects ws cs ks (fpTrap el) :=
    call (fun _ => access) (fun _ => done)
  have el3 : ProgramEffects ws cs ks (checkEL3 k) := test (test (raise _) (trap EL3)) tail
  have cptr : ProgramEffects ws cs ks (checkCptr k) := by
    apply askEL2
    intro enabled
    cases enabled
    · exact el3
    · exact test (bump (test (trap EL2) el3)) (test (trap EL2) el3)
  unfold SimdAccess.checkFpen
  apply askHost
  intro host
  cases host
  · exact bump (test (trap EL1) cptr)
  · exact cptr

end ProgramEffects
end IsaWitness.Std.Forms.ScalarFP
