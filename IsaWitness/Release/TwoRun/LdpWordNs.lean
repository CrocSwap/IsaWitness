/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpXH
public import IsaWitness.Release.TwoRun.LdpWord

/-!
# `Release.TwoRun.LdpWordNs`: the `LDP` word rule with `SPESampleSubclass` secret (D2122 E2')

`ldpWord_spairNs` is `LdpWord.ldpWord_spair` with `hsys` asking only `Forms.TwoRun.sysReadsNs`
public (all of `LdstKit.sysReads` but `SPESampleSubclass`). A card's public set cannot hold
`SPESampleSubclass`: it is `CycleAmbient`, so the C6 cycle frame needs it secret. The SPE
sampling tail is the only reader of that register; it runs only when `SPESampleInFlight`, which
the record's `noSPE` excludes in every `I` state (`SpeIdle`'s second case). Through
`ldp_decodeExecute_spairWXHNs`, which is `ldp_decodeExecute_spairWXH` on the `_ns` rule
`DecodePX.sldpOffset_decode_pair_at_ns_PX` (no `hsys` over the whole of `sysReads`).
Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.TwoRun.LdpWordNs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.FormsStep.LoadStorePair
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpWord
set_option autoImplicit false

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

/-- `ldp_decodeExecute_spairWXH` with `hsys` over `sysReadsNs` and `hnoSPE` giving `SpeIdle`. -/
theorem ldp_decodeExecute_spairWXHNs
    {pub : List Loc} {pubMem : Nat → Prop} {I R : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hLR : ∀ s, I s → LoadReady pubMem s)
    (hwalk : ∀ s₁ s₂, SLow ⟨aluLab pub pubMem, I⟩ s₁ s₂ → WalkRegsEqHDE s₁.regs s₂.regs)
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
    (hRn31 : x.Rn.toNat ≠ 31)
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
  exact decodeExecute_spair_of_sruleE_R Impl.Forms.LoadStore.LdpOffset.data.encode x hpc hready
    hhalt hnoerr fun pc _ _ hu hu' hs =>
      DecodePX.sldpOffset_decode_pair_at_ns_PX step_LdpOffset
        (fun _ _ h => faultPostRel_of_slow h) hf hsys (Or.inr hnoSPE)
        (fun s h => (hLR s h).memPrem.lse2) (P := AccRegsOk) hP hocc hYsee
        (fun s h hspe => absurd hspe (by rw [hnoSPE s h]; decide)) real x
        (fun va acc hacc s₁' s₂' hs' hva => by
          have hva₂ : va = (if x.Rn.toNat = 31 then s₂'.regs.SP_EL0
              else Impl.Forms.AddSubShift.rd64 x.Rn s₂'.regs) +
              Impl.Forms.LoadStore.LdpOffset.offset x := by
            simp only [hva, hRn31, ↓reduceIte, rd64_low hRn s₁' s₂' hs'.1]
          exact memReadP_spairAtE_dischargedWH hLR (hwalk) hYeq hYup hctl va
            (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
            (Impl.Forms.LoadStore.LdpOffset.tc x) hn acc hacc hs'
            (hva ▸ haligned s₁' hs'.2.1) (hva₂ ▸ haligned s₂' hs'.2.2))
        hRn31 hRn hY1 hY2 pc hu hu' hs

/-- **E2'.** One signed-offset `LDP` word's two-run relation, `SPESampleSubclass` secret. -/
theorem ldpWord_spairNs
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {I R : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hsub : ∀ l ∈ IsaWitness.Release.TwoRun.cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (higp : Loc.bBool .InGuardedPage ∈ pub)
    (Inv : LdpStepInv pubMem r₀ I)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields) (hsf : x.sf = 1#1)
    (hne : Impl.Forms.LoadStore.LdpOffset.ovLDP x = false) (hRn31 : x.Rn.toNat ≠ 31)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hY1 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
    (haligned : ∀ s, I s →
      PairAlignedInScopeAtP (Impl.Forms.AddSubShift.rd64 x.Rn s.regs +
          Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 64) (Impl.Forms.LoadStore.LdpOffset.tc x) s)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hbti : ∀ s, I s → R s → btiFault { s with regs :=
      (Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs) } = false)
    (hlse : ∀ s, I s → R s → featureAt s.regs .FEAT_LSE2 = true)
    (hcall : ∀ s, I s → R s → ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP
        (Impl.Forms.AddSubShift.rd64 x.Rn s.regs + Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 64)
        (Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs)) true)).run st =
        .ok v t) :
    SPairM gradeEraseValue
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      (((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rt)).drop
        (Impl.LdstKit.xFp x.Rt2)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LoadStore.LdpOffset.data.encode x))
      (__DecodeExecute (real := real) .__A64
        (Impl.Forms.LoadStore.LdpOffset.data.encode x)) := by
  have hd : Impl.Forms.LoadStore.LdpOffset.dsz x = 64 := by
    simp [Impl.Forms.LoadStore.LdpOffset.dsz, hsf]
  refine ldp_decodeExecute_spairWXHNs hf hpc hsys hctl x Inv.loadReady
    (walk_of_inv Inv hsub higp) Inv.sameRegs Inv.leafUpdate Inv.occ Inv.see Inv.noSPE hY1 hY2
    Inv.accRegs (fun s h => by simpa [hRn31, hd] using haligned s h) hRn31 hRn
    (fun s h => IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff.haltedAt_false_of_debugOff
      (Inv.debugOff s h)) hready
    (fun pc s e t hI hR herr => ?_)
  obtain ⟨t', hok⟩ := LdpDecodeOk.ldp_decode_ok (real := real) x hsf hne hRn31 pc
    (hready s hI hR) (hbti s hI hR) (hlse s hI hR) (hcall s hI hR)
  rw [hok] at herr
  cases herr

end IsaWitness.Release.TwoRun.LdpWordNs
