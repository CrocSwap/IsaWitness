/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Ready
public import IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.BtiStep.Defs

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions BtiStep EodCases
set_option autoImplicit false
variable {m : String} {k : Key m} {d : Descriptor k} {F : Type}

theorem caseSat (idx : -1 < d.seeIndex) (floor : d.seeFloor = none) (D : Bool → F → Prog) :
    ∀ c ∈ EodCases.cases D d.seeIndex [], ∃ s : State, Ready d s ∧ c.ctx.Holds s.regs := by
  intro c hc
  have one (b : Bool) : ∃ s : State, Ready d s ∧ (EodCases.caseB D d.seeIndex [] b).ctx.Holds s.regs := by
    refine ⟨readyState b, ?_, ?_⟩
    · refine ⟨rfl, rfl, readyState_aa64 b, ?_, ?_, ?_, readyState_implementationParameters b,
        readyState_securityEncoding b, readyState_census b⟩
      · show Register.SEE.get (Register.SEE.set (-1) _) < d.seeIndex
        simp only [Register.SEE, Regs.ref_Int, RegMap.set_same]
        exact idx
      · intro i hi; rw [floor] at hi; cases hi
      · exact ⟨readyState_off b _ (by decide) (by decide), readyState_off b _ (by decide) (by decide),
          readyState_off b _ (by decide) (by decide)⟩
    · intro a ha; simp only [EodCases.caseB, List.mem_singleton] at ha; subst ha
      simp [Atom.holds, readyState_bti]
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one false
  obtain rfl := List.mem_singleton.mp hc
  exact one true

theorem caseCovers (D : Bool → F → Prog) (s : State) (_ : Ready d s) :
    ∃ c ∈ EodCases.cases D d.seeIndex [], c.ctx.Holds s.regs := by
  refine ⟨EodCases.caseB D d.seeIndex [] (featureAt s.regs .FEAT_BTI),
    by cases featureAt s.regs .FEAT_BTI <;> simp [EodCases.cases], ?_⟩
  intro a ha; simp only [EodCases.caseB, List.mem_singleton] at ha; subst ha; simp [Atom.holds]

theorem caseStep (D : Bool → F → Prog) (enc : F → BitVec 32)
    (h : ∀ b (real : Type) [SailReal real] (x : F) (pc : Int) (s : State), Ready d s →
      featureAt s.regs .FEAT_BTI = b → __DecodeA64 (real := real) pc (enc x) s =
        (D b x).run { s with regs := Register.SEE.set d.seeIndex s.regs }) :
    ∀ c ∈ EodCases.cases D d.seeIndex [], ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
      Ready d s → c.ctx.Holds s.regs → __DecodeA64 (real := real) pc (enc x) s = (c.prog real x).run s := by
  intro c hc real _ x pc s ready ctx
  have hb : ∀ b, c = EodCases.caseB D d.seeIndex [] b → featureAt s.regs .FEAT_BTI = b := by
    intro b hcb; subst hcb
    have := ctx _ (List.Mem.head _); simpa [Atom.holds] using this
  rcases List.mem_cons.1 hc with rfl | hc
  · exact h false real x pc s ready (hb false rfl)
  obtain rfl := List.mem_singleton.mp hc
  exact h true real x pc s ready (hb true rfl)

end IsaWitness.Std.RegistryV2.Sve
end
