/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.SveV1.P
public import IsaWitness.Forms.Sve.Table0
import IsaWitness.Forms.Table.BasicFields
import IsaWitness.Forms.AddSubImm.Table0

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.ModelIface
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- Reuse both BTI witnesses of ADD. Its SEE bound 18 is below all eight keys. -/
theorem readySat (k : DeltaKey) (b : Bool) :
    ∃ s : State, Ready k s ∧ featureAt s.regs .FEAT_BTI = b := by
  have lift (s : State) (ready : UserReady AddSubImm.Add.form s) : Ready k s :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0,
      Int.lt_trans (show Model.Register.SEE.get s.regs < 18 from ready.seeLt)
        (show (18 : Int) < k.desc.see from by cases k <;> decide),
      ready.noAArch32Above, ready.implementationParameters, ready.securityEncoding, ready.census⟩
  have witness := IsaWitness.Forms.Export.sat AddSubImm.Add.form AddSubImm.Add.data rfl
  cases b
  · obtain ⟨s, ready, ctx⟩ := witness _ (List.Mem.head _)
    refine ⟨s, lift s ready, ?_⟩
    have bit := ctx (.feature .FEAT_BTI false) (List.Mem.head _)
    simpa [Atom.holds] using bit
  · obtain ⟨s, ready, ctx⟩ := witness _ (List.Mem.tail _ (List.Mem.head _))
    refine ⟨s, lift s ready, ?_⟩
    have bit := ctx (.feature .FEAT_BTI true) (List.Mem.head _)
    simpa [Atom.holds] using bit

theorem sat {F : Type} (k : DeltaKey) (D : Bool → F → Prog) (ks : List Nat) :
    ∀ c ∈ EodCases.cases D k.desc.see ks, ∃ s, Ready k s ∧ c.ctx.Holds s.regs := by
  intro c h
  have both (b : Bool) :
      ∃ s, Ready k s ∧ (EodCases.caseB D k.desc.see ks b).ctx.Holds s.regs := by
    obtain ⟨s, ready, h⟩ := readySat k b
    refine ⟨s, ready, ?_⟩
    intro a ha
    change a ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, h]
  rcases List.mem_cons.mp h with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

theorem covers {F : Type} (k : DeltaKey) (D : Bool → F → Prog) (ks : List Nat) :
    ∀ s, Ready k s → ∃ c ∈ EodCases.cases D k.desc.see ks, c.ctx.Holds s.regs := by
  intro s _
  let b := featureAt s.regs .FEAT_BTI
  refine ⟨EodCases.caseB D k.desc.see ks b, ?_, ?_⟩
  · unfold EodCases.cases
    cases b <;> simp
  · intro a ha
    change a ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, b]

end IsaWitness.Forms.Impl.Forms.Sve
