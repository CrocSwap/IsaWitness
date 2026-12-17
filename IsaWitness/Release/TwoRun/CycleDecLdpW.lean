/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpR
public import IsaWitness.Release.TwoRun.MemReadPProofW

/-!
# `Release.TwoRun.CycleDecLdpW`: the LDP cycle decode rule without `LoadTableInv` (CT0 O9b)

`ldp_decodeExecute_spairW`: `ldp_decodeExecute_spairY` at any invariant `I` in place of
`LoadTableInv r₀ pubMem ∧ Y`. The read pair is `memReadP_spairAtE_dischargedW`. It asks per-state
`LoadReady` at `I` states (`hLR`) and `WalkRegsEq` of related pairs (`hwalk`), not one baseline
register file shared by both runs. That fits labels whose public list omits `_EDSCR` (the CT0
chain: `WalkBase r0` in the scope, `O13b`). The other premises are `spairY`'s, at `I`: `I`
survives a read walk's leaf update (`hYup`), register- and memory-preserving steps (`hYeq`),
oracle occupancy (`hocc`), the decode's `SEE` write, the two register writes, and has no SPE
sample in flight. The alignment `PairAlignedInScopeAtP` and `AccRegsOk` are asked at `I` states.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.FormsStep.LoadStorePair
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
set_option autoImplicit false

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

/-- LDP (signed offset): the cycle's decode step from `⟨aluLab pub pubMem, I ∧ R⟩` to the `I`
label minus `Rt` and `Rt2`, the read pair discharged by `memReadP_spairAtE_dischargedW`. -/
theorem ldp_decodeExecute_spairW
    {pub : List Loc} {pubMem : Nat → Prop} {I R : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hLR : ∀ s, I s → LoadReady pubMem s)
    (hwalk : ∀ s₁ s₂, SLow ⟨aluLab pub pubMem, I⟩ s₁ s₂ → WalkRegsEq s₁.regs s₂.regs)
    (hYeq : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → I s → I t)
    (hYup : ∀ (s : State) (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access)
      (alt : Translate.Alt), I s → Translate.cfgAt s va = some c →
      acc.write = false → alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts →
      I { s with mem := Translate.applyUpdate c.ee s.mem alt.update })
    (hocc : SInvOccIndep I)
    (hYsee : ∀ s, I s →
      I { s with regs := Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs })
    (hnoSPE : ∀ s, I s → Register.SPESampleInFlight.get s.regs = false)
    (hY1 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
    (hP : ∀ s, I s → AccRegsOk s.regs)
    (haligned : ∀ s, I s →
      PairAlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
        (Impl.Forms.LoadStore.LdpOffset.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, I⟩ ⟨aluLab pub pubMem, I⟩
      ⟨aluLab pub pubMem, I⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, I⟩)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) :
        SailM Unit) s = .error e t → False) :
    SPairM gradeEraseValue
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      (((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rt)).drop
        (Impl.LdstKit.xFp x.Rt2)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LoadStore.LdpOffset.data.encode x))
      (__DecodeExecute (real := real) .__A64
        (Impl.Forms.LoadStore.LdpOffset.data.encode x)) := by
  have hn : Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 8 ∨
      Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 16 := by
    unfold Impl.Forms.LoadStore.LdpOffset.dsz Impl.LdstKit.pbytes2 Impl.LdstKit.pbytes
    split <;> decide
  exact ldp_decodeExecute_spairR (I := I) hf hpc hsys
    (fun s h => (hLR s h).memPrem.lse2) hocc (P := AccRegsOk) hP hYsee
    (fun s h hspe => absurd hspe (by rw [hnoSPE s h]; decide))
    x
    (fun va acc hacc s₁' s₂' hs' hva => by
      have hva₂ : va = (if x.Rn.toNat = 31 then s₂'.regs.SP_EL0
          else Impl.Forms.AddSubShift.rd64 x.Rn s₂'.regs) +
          Impl.Forms.LoadStore.LdpOffset.offset x := by
        rw [hva]
        split
        · have hsp := (sysEq_of_sys (fun l hl => hs'.1.regs l (hsys l hl))).sp
          rw [hsp]
        · rw [rd64_low hRn s₁' s₂' hs'.1]
      exact memReadP_spairAtE_dischargedW hLR (hwalk) hYeq hYup hctl va
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
        (Impl.Forms.LoadStore.LdpOffset.tc x) hn acc hacc hs'
        (hva ▸ haligned s₁' hs'.2.1) (hva₂ ▸ haligned s₂' hs'.2.2))
    hexc hundef hRn hY1 hY2 hhalt hready hnoerr

end IsaWitness.Release.TwoRun
