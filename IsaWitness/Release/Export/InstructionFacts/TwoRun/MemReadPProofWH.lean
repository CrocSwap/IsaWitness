/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadPProofWH
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.PipePair
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.TwoRunFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000
open IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release.TwoRun.LdpScope Load
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (loadAcc)
export _root_.IsaWitness.Release.TwoRun (memReadP_spairAtE_dischargedWH)

/-- One mapped 16-byte access with its full invariant stable under read updates. -/
theorem pairedRead : ∃ (pub : List Loc) (pubMem : Nat → Prop) (inv : Regs → Prop)
    (sinv : State → Prop),
    (∀ s, sinv s → LoadReady pubMem s) ∧
    (∀ s₁ s₂, SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ s₁ s₂ →
      WalkRegsEqHDE s₁.regs s₂.regs) ∧
    (∀ s t : State, t.regs = s.regs → t.mem = s.mem → sinv s → sinv t) ∧
    (∀ (s : State) (va : BitVec 64) (c : Cfg) (acc : Access) (alt : Alt),
      sinv s → cfgAt s va = some c → acc.write = false →
      alt ∈ (translate c (memOf s) acc va).alts →
      sinv { s with mem := applyUpdate c.ee s.mem alt.update }) ∧
    (∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub) ∧
    ∃ (va : BitVec 64) (n : Nat) (tag : Bool),
    (n = 8 ∨ n = 16) ∧
    ∃ acc : AccessDescriptor,
    (∃ D r, acc = Mem.accGPR0 .MemOp_LOAD false false tag D r ∧ AccRegsOk r) ∧
    ∃ s₁ s₂ : State,
    (SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ s₁ s₂) ∧
    (PairAlignedInScopeAtP va n tag s₁) ∧ (PairAlignedInScopeAtP va n tag s₂) := by
  letI := IsaWitness.Std.SveV1.stepSupplier
  let Y := fun s : State => LdpScope (fun _ => True) 0#64 s ∧ s.regs = piped.regs
  refine ⟨ArchFacts.translationControlLocs, fun _ => True, fun _ => True, Y,
    fun _ h => h.1.1, ?_, fun _ _ hr hm h => ⟨ldpScope_regs_mem hr hm h.1, hr.trans h.2⟩,
    fun _ _ _ _ _ h hc hw ha => ⟨ldpScope_applyUpdate hc hw ha h.1, h.2⟩,
    fun _ h => h, 0, 16, true, Or.inr rfl,
    Mem.accGPR0 .MemOp_LOAD false false true loadAcc piped.regs,
    ⟨loadAcc, piped.regs, rfl, scope.2.1⟩, piped, piped,
    ⟨⟨?_, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, ⟨scope, rfl⟩, scope, rfl⟩,
    scope.2.2, scope.2.2⟩
  · intro s t h
    rw [h.2.1.2, h.2.2.2]
    exact walkRegsEqHDE_refl _
  · have hA : ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
    exact fun l _ => hA.agree_of_frames (fp := []) (g := id) (fun _ => rfl)
      (fun _ h => nomatch h) piped.regs l (List.mem_singleton_self l)

end IsaWitness.Release.Export.InstructionFacts.TwoRun
