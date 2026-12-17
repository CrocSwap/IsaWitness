/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpW
public import IsaWitness.Release.TwoRun.MemReadDecodePX

/-!
# `Release.TwoRun.CycleDecLdpX`: the LDP cycle decode rules for a non-SP base, no `hexc` / `hundef`

`ldp_decodeExecute_spairRX` / `ldp_decodeExecute_spairWX`: `ldp_decodeExecute_spairR` /
`ldp_decodeExecute_spairW` with `hRn31 : x.Rn.toNat ≠ 31` in place of `hexc` and `hundef`, through
`DecodePX.sldpOffset_decode_pair_at_ns_PX`. `hexc` (the SP-alignment fault pairing) is
unsatisfiable at labels whose invariant pins EL0, since the fault's exception entry leaves EL0
before it throws: the R/W rules are vacuous there (D2049, reviewer-2 HIGH). These are the rules for
the CT0 LDP words (`Rn ∈ {0, 1}`). Not a CT0 claim.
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

/-- `ldp_decodeExecute_spairR` for a non-SP base, with neither `hexc` nor `hundef`. -/
theorem ldp_decodeExecute_spairRX
    {pub : List Loc} {pubMem : Nat → Prop} {I R : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hlse : ∀ s, I s → featureAt s.regs .FEAT_LSE2 = true)
    (hocc : SInvOccIndep I) {P : Regs → Prop} (hP : ∀ s, I s → P s.regs)
    (hsinvSee : ∀ s, I s →
      I { s with regs := Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs })
    (hsinvS : ∀ s, I s → Register.SPESampleInFlight.get s.regs = true →
      I { s with regs := Impl.LdstKit.speGPR s.regs })
    (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hreadP : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = Impl.Mem.accGPR0 .MemOp_LOAD false false
        (Impl.Forms.LoadStore.LdpOffset.tc x) D r ∧ P r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, I⟩ s s' →
        va = (if x.Rn.toNat = 31 then s.regs.SP_EL0 else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          Impl.Forms.LoadStore.LdpOffset.offset x →
        SPairAtE gradeEraseValue (FaultPostRel pubMem) ⟨aluLab pub pubMem, I⟩ (fun _ _ => True)
          (Std.Call.mem (Mem.Call.readP va
            (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x)) acc true)).run
          (Std.Call.mem (Mem.Call.readP va
            (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x)) acc true)).run
          s s')
    (hRn31 : x.Rn.toNat ≠ 31)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hsinv1 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hsinv2 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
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
        (Impl.Forms.LoadStore.LdpOffset.data.encode x)) :=
  decodeExecute_spair_of_sruleE_R Impl.Forms.LoadStore.LdpOffset.data.encode x hpc hready hhalt
    hnoerr fun pc _ _ hu hu' hs =>
      DecodePX.sldpOffset_decode_pair_at_ns_PX step_LdpOffset
        (fun _ _ h => faultPostRel_of_slow h) hf
        (IsaWitness.Forms.TwoRun.sysNs_of_all hsys)
        (IsaWitness.Forms.TwoRun.SpeIdle.of_pub (hsys _ IsaWitness.Forms.TwoRun.subclass_mem))
        hlse P hP hocc hsinvSee hsinvS real x hreadP hRn31 hRn hsinv1 hsinv2 pc hu hu' hs

/-- `ldp_decodeExecute_spairW` for a non-SP base, with neither `hexc` nor `hundef`. -/
theorem ldp_decodeExecute_spairWX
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
  exact ldp_decodeExecute_spairRX (I := I) hf hpc hsys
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
    hRn31 hRn hY1 hY2 hhalt hready hnoerr

end IsaWitness.Release.TwoRun
