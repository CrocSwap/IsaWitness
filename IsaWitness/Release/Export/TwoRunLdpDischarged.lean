/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadPProof
import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepLoadStorePair

/-!
# [X] `Release.Export.TwoRunLdpDischarged`: discharged two-run rule for `LdpOffset` (D1712 WS7)

Full Grades single-step contract (`TwoRunStepFullP`, including progress equivalence across both
normal-return and translation-fault outcomes) for the model's decoder on `Forms.LoadStore.LdpOffset`
(`LDP` 32/64-bit signed offset, covering both `inQuantity16 va n = true` single 16B/8B reads and
`inQuantity16 va n = false` 2x half-width split reads such as `LDP` at `x0 + 8` / `x0 + 24` in
`Secp256k1.Words.lessThanBit`), with the open `MemReadPair` obligation **DISCHARGED** via
`Release.TwoRun.memReadP_spairAtE_discharged` and `Release.TwoRun.tablesPublic_applyUpdate`.
Fault-branch `SLow` gap (WS4 MED-1 / O6): `FaultSLowPair` (re-exported below) names the explicit
`OPEN` obligation needed only for Phase C CT joins past a resolved Data Abort.
-/

public section
-- DEPRECATED (vacuous: uses `PairAlignedInScopeAt`); use `Release.Export.TwoRunLoadDischargedP`.
namespace IsaWitness.Release.Export.TwoRunLdpDischarged
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

export IsaWitness.Release.TwoRun (PairAlignedInScopeAt memReadP_spairAtE_discharged FaultSLowPair)

/-- `LdpOffset` (`LDP` 32/64-bit signed offset): discharged `TwoRunStepFullP` dropping both
`xFp x.Rt` and `xFp x.Rt2` from `pub`, without `MemReadPair`. -/
theorem ldpOffset_twoRunFull_discharged
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdpOffset.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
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
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdpOffset.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdpOffset.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem
      (((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)).pub
      pubMem cardInv := by
  have hpc' : Loc.field ._PC ∈
      (((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)).pub := by
    simp only [Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact ⟨⟨hpc, fun w hw => xFp_misses (fun _ e => by cases e) w hw⟩,
      fun w hw => xFp_misses (fun _ e => by cases e) w hw⟩
  have hn : Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 8 ∨
      Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 16 := by
    unfold Impl.Forms.LoadStore.LdpOffset.dsz Impl.LdstKit.pbytes2 Impl.LdstKit.pbytes
    split <;> decide
  exact twoRunStepFullP_of_spairE_cardInv
    (S := ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (S' := ((⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ : SLab).drop
      (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2))
    (E := FaultPostRel pubMem)
    (P := UserReady Impl.Forms.LoadStore.LdpOffset.form)
    (m := (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) :
      SailM Unit))
    hcard hcard_step hpc' (sReadyPub_of_readyPub hready)
    (fun {s₁ s₂} hu₁ hu₂ hs =>
      sldpOffset_decode_pair_at step_LdpOffset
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
        pc hu₁ hu₂ hs)

end IsaWitness.Release.Export.TwoRunLdpDischarged
