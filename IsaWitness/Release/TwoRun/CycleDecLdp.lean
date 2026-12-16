/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecAluShift
public import IsaWitness.Release.TwoRun.MemReadPProof
public import IsaWitness.Release.Export.FormsStepLoadStorePair

/-!
# `Release.TwoRun.CycleDecLdp`: LDP's cycle decode step (CT0 A3)

`ldp_decodeExecute_spair`: the cycle's decode step for `LDP` (32/64-bit, signed offset) at the
label `⟨aluLab pub pubMem, LoadTableInv r₀ pubMem ∧ X⟩`, dropping `Rt` and `Rt2`, with the memory
read pair DISCHARGED (`memReadP_spairAtE_discharged`, as in `TwoRunLdpDischarged`). The
decoder rule relates fault outcomes only by `FaultPostRel` (public memory; the full `SLow` there
is the OPEN `FaultSLowPair`); here the fault branch is excluded instead by the single-run premise
`hnoerr` (the decode does not fail from a state of the invariant: at the card's LDP sites the 16
bytes are EL0-readable). `X` is any extra state invariant kept by the decode (`hXok`), so the step
joins a cycle whose invariant is stronger than `LoadTableInv`.

Generic tools: `SPairAtE.toSPairAt_noerr` (an error-parameterized pair is a plain one when the
first run cannot fail) and `SPairAt.strengthen_ok` (a single-run-kept conjunct joins the output
state invariant). Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

/-- An error-parameterized pair is a plain pair (any error label) when the first run cannot
fail. -/
theorem SPairAtE.toSPairAt_noerr {ε α β : Type} {er : Event → Event} {E : State → State → Prop}
    {Se S' : SLab} {V : α → β → Prop} {m : EStateM ε State α} {m' : EStateM ε State β}
    {s s' : State} (h : SPairAtE er E S' V m m' s s') (hno : ∀ e t, m s = .error e t → False) :
    SPairAt er Se S' V m m' s s' := by
  unfold SPairAtE SPairAt at *
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at h; exact h
    | error e t' => rw [h₁, h₂] at h; exact h.elim
  | error e t => exact (hno e t h₁).elim

/-- A conjunct kept by both runs on their normal outcomes joins the output state invariant. -/
theorem SPairAt.strengthen_ok {ε α β : Type} {er : Event → Event} {Se : SLab} {L' : Lab}
    {I' X : State → Prop} {V : α → β → Prop} {m : EStateM ε State α}
    {m' : EStateM ε State β} {s s' : State} (h : SPairAt er Se ⟨L', I'⟩ V m m' s s')
    (hX : ∀ a t, m s = .ok a t → X t) (hX' : ∀ b t, m' s' = .ok b t → X t) :
    SPairAt er Se ⟨L', fun u => I' u ∧ X u⟩ V m m' s s' := by
  unfold SPairAt at *
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' =>
      rw [h₁, h₂] at h
      exact ⟨h.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1, hX a t h₁⟩, ⟨h.2.2.2.2, hX' b t' h₂⟩⟩
    | error e t' => rw [h₁, h₂] at h; exact h.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at h; exact h.elim
    | error e' t' => rw [h₁, h₂] at h; exact h

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

/-- LDP (signed offset): the cycle's decode step, `Rt` and `Rt2` dropped, memory read pair
discharged, fault branch excluded by `hnoerr`. -/
theorem ldp_decodeExecute_spair
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {X : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      PairAlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
        (Impl.Forms.LoadStore.LdpOffset.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hhalt : ∀ s, LoadTableInv r₀ pubMem s ∧ X s → haltedAt s.regs = false)
    (hready : ∀ s, LoadTableInv r₀ pubMem s ∧ X s →
      UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hnoerr : ∀ (pc : Int) s e t, LoadTableInv r₀ pubMem s ∧ X s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) :
        SailM Unit) s = .error e t → False)
    (hXok : ∀ (pc : Int) s t, LoadTableInv r₀ pubMem s ∧ X s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) :
        SailM Unit) s = .ok () t → X t) :
    SPairM gradeEraseValue
      ⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ X s⟩
      ⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ X s⟩
      (((⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ X s⟩ : SLab).drop
        (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LoadStore.LdpOffset.data.encode x))
      (__DecodeExecute (real := real) .__A64
        (Impl.Forms.LoadStore.LdpOffset.data.encode x)) := by
  have hn : Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 8 ∨
      Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 16 := by
    unfold Impl.Forms.LoadStore.LdpOffset.dsz Impl.LdstKit.pbytes2 Impl.LdstKit.pbytes
    split <;> decide
  refine decodeExecute_spair_of_srule Impl.Forms.LoadStore.LdpOffset.data.encode x hpc hready
    hhalt fun pc s₁ s₂ hu₁ hu₂ hs => ?_
  have hsL : SLow ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ s₁ s₂ :=
    ⟨hs.1, hs.2.1.1, hs.2.2.1⟩
  have hE := sldpOffset_decode_pair_at step_LdpOffset
    (fun _ _ h => faultPostRel_of_slow h) hf hsys
    (fun s h => (h.memPrem s h.baseline).lse2)
    (loadTableInv_occIndep r₀ pubMem)
    (fun s h => loadTableInv_see r₀ pubMem _ s h)
    (fun s h hspe => absurd hspe (by rw [h.noSPE]; decide))
    real x
    (fun va acc hacc s₁' s₂' hs' hva => by
      have hva₂ : va = (if x.Rn.toNat = 31 then s₂'.regs.SP_EL0
          else Impl.Forms.AddSubShift.rd64 x.Rn s₂'.regs) +
          Impl.Forms.LoadStore.LdpOffset.offset x := by
        rw [hva]
        split
        · have hsp := (sysEq_of_sys (fun l hl => hs'.1.regs l (hsys l hl))).sp
          rw [hsp]
        · rw [rd64_low hRn s₁' s₂' hs'.1]
      exact memReadP_spairAtE_discharged hctl hsee va
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
        (Impl.Forms.LoadStore.LdpOffset.tc x) hn acc hacc hs'
        (hva ▸ haligned s₁' hs'.2.1) (hva₂ ▸ haligned s₂' hs'.2.2))
    hexc hundef hRn
    (fun v s h => loadTableInv_writeX64 r₀ pubMem x.Rt v s h)
    (fun v s h => loadTableInv_writeX64 r₀ pubMem x.Rt2 v s h)
    pc hu₁ hu₂ hsL
  exact SPairAt.strengthen_ok
    (SPairAtE.toSPairAt_noerr hE fun e t h => hnoerr pc s₁ e t hs.2.1 h)
    (fun _ t h => hXok pc s₁ t hs.2.1 h) (fun _ t h => hXok pc s₂ t hs.2.2 h)

end IsaWitness.Release.TwoRun
