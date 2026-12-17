/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdp
public import IsaWitness.Release.TwoRun.CycleDecAluShiftR
public import IsaWitness.Release.TwoRun.MemReadPProofY
public import IsaWitness.Release.TwoRun.MemReadDecodeP

/-!
# `Release.TwoRun.CycleDecLdpR`: a satisfiable cycle decode rule for LDP (CT0 O9b)

`ldp_decodeExecute_spair` asks `∀ s, LoadTableInv ∧ X → UserReady LdpOffset.form s` and keeps
`LoadTableInv ∧ X` after the decode (`hXok`), where the decode has set
`SEE := LdpOffset.form.seeIndex`. Since `UserReady` has `SEE < seeIndex`, only an empty invariant
meets both: the rule is sound but unusable (the vacuity that `CycleDecAluShiftR` fixes for the
register ALU forms). Its `haligned` also ranges over every `LoadTableInv` state, so it cannot use
the card's own scope.

Here, as in `CycleDecAluShiftR`:
* the start label is `⟨aluLab pub pubMem, I ∧ R⟩`. `R` gives `UserReady` and the absence of a decode
  error (`hnoerr`) and need not survive the decode;
* the end label is the `I` label minus `Rt` and `Rt2`;
* `I` is any state invariant closed under the decode's register writes (`SEE`, the SPE tail, the
  two `writeX64`), occupancy-independent, with FEAT_LSE2;
* the memory read pair at `I` is a premise (`hreadP`, as in `sldpOffset_decode_pair_at`).

LDP's decoder rule relates fault outcomes only by `FaultPostRel`, so the lift
(`decodeExecute_spair_of_sruleE_R`) takes an error-parameterized rule and excludes the first run's
error by `hnoerr` at the `I ∧ R` start state.

`ldp_decodeExecute_spairY` instantiates `I := LoadTableInv r₀ pubMem ∧ Y` and discharges the read
pair with `MemReadPProofY.memReadP_spairAtE_dischargedY`. Every `LoadTableInv` closure fact is
proved, so what remains on `Y` is: kept by equal registers and memory, by a walk's leaf update, by
the `SEE` write and by the two `writeX64`. The alignment (`PairAlignedInScopeAtP`) is asked only at
`LoadTableInv ∧ Y` states, so the card's scope can carry it. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `decodeExecute_spair_of_srule_R` for a decoder rule whose error outcomes are related only by
`Err`: the first run's error is excluded at the `I ∧ R` start state by `hnoerr`. -/
theorem decodeExecute_spair_of_sruleE_R {L : Lab} {I R : State → Prop} {S' : SLab}
    {Err : State → State → Prop} {form : Form} {Fields : Type}
    (encode : Fields → BitVec 32) (x : Fields) (hpc : Loc.field ._PC ∈ L.pub)
    (hready : ∀ s, I s → R s → UserReady form s)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .error e t → False)
    (hrule : ∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      SLow ⟨L, I⟩ s s' → SPairAtE er Err S' (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s') :
    SPairM er ⟨L, fun s => I s ∧ R s⟩ ⟨L, fun s => I s ∧ R s⟩ S' Eq
      (__DecodeExecute (real := real) .__A64 (encode x))
      (__DecodeExecute (real := real) .__A64 (encode x)) :=
  have hbody : SPairM er ⟨L, fun s => I s ∧ R s⟩ ⟨L, fun s => I s ∧ R s⟩ S' Eq
      (decodeBody (real := real) (encode x)) (decodeBody (real := real) (encode x)) :=
    decodeBody_spair (encode x) hpc fun s s' hs =>
      SPairAtE.toSPairAt_noerr (hrule _ s s' (hready s hs.2.1.1 hs.2.1.2)
        (hready s' hs.2.2.1 hs.2.2.2) ⟨hs.1, hs.2.1.1, hs.2.2.1⟩)
        (fun e t h => hnoerr _ s e t hs.2.1.1 hs.2.1.2 h)
  decodeExecute_spair' (encode x) (SLab.Le.refl _) (fun s h => hhalt s h.1)
    (fun s h => hhalt s h.1) hbody hbody

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

/-- LDP (signed offset): the cycle's decode step from the `I ∧ R` label to the `I` label minus
`Rt` and `Rt2`, the memory read pair at `I` given (`hreadP`). -/
theorem ldp_decodeExecute_spairR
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
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, I⟩ ⟨aluLab pub pubMem, I⟩
      ⟨aluLab pub pubMem, I⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, I⟩)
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
      sldpOffset_decode_pair_at_ns_P step_LdpOffset (fun _ _ h => faultPostRel_of_slow h) hf
        (IsaWitness.Forms.TwoRun.sysNs_of_all hsys)
        (IsaWitness.Forms.TwoRun.SpeIdle.of_pub (hsys _ IsaWitness.Forms.TwoRun.subclass_mem))
        hlse P hP hocc hsinvSee hsinvS real x hreadP hexc hundef hRn hsinv1 hsinv2 pc hu hu' hs

/-- LDP (signed offset): the cycle's decode step from `⟨aluLab pub pubMem, (LoadTableInv ∧ Y) ∧ R⟩`
to the `LoadTableInv ∧ Y` label minus `Rt` and `Rt2`, the memory read pair discharged
(`memReadP_spairAtE_dischargedY`) with the alignment asked at `LoadTableInv ∧ Y` states. -/
theorem ldp_decodeExecute_spairY
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {Y R : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hYeq : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → Y s → Y t)
    (hYup : ∀ (s : State) (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access)
      (alt : Translate.Alt), LoadTableInv r₀ pubMem s → Y s → Translate.cfgAt s va = some c →
      acc.write = false → alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts →
      Y { s with mem := Translate.applyUpdate c.ee s.mem alt.update })
    (hYsee : ∀ s, Y s →
      Y { s with regs := Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs })
    (hY1 : ∀ v s, Y s → Y { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, Y s → Y { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
    (hP : ∀ s, LoadTableInv r₀ pubMem s → Y s → AccRegsOk s.regs)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s → Y s →
      PairAlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
        (Impl.Forms.LoadStore.LdpOffset.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ Y s⟩
      ⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ Y s⟩
      ⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ Y s⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue
      ⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ Y s⟩)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hhalt : ∀ s, LoadTableInv r₀ pubMem s ∧ Y s → haltedAt s.regs = false)
    (hready : ∀ s, LoadTableInv r₀ pubMem s ∧ Y s → R s →
      UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hnoerr : ∀ (pc : Int) s e t, LoadTableInv r₀ pubMem s ∧ Y s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) :
        SailM Unit) s = .error e t → False) :
    SPairM gradeEraseValue
      ⟨aluLab pub pubMem, fun s => (LoadTableInv r₀ pubMem s ∧ Y s) ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => (LoadTableInv r₀ pubMem s ∧ Y s) ∧ R s⟩
      (((⟨aluLab pub pubMem, fun s => LoadTableInv r₀ pubMem s ∧ Y s⟩ : SLab).drop
        (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LoadStore.LdpOffset.data.encode x))
      (__DecodeExecute (real := real) .__A64
        (Impl.Forms.LoadStore.LdpOffset.data.encode x)) := by
  have hn : Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 8 ∨
      Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x) = 16 := by
    unfold Impl.Forms.LoadStore.LdpOffset.dsz Impl.LdstKit.pbytes2 Impl.LdstKit.pbytes
    split <;> decide
  exact ldp_decodeExecute_spairR (I := fun s => LoadTableInv r₀ pubMem s ∧ Y s) hf hpc hsys
    (fun s h => (h.1.memPrem s h.1.baseline).lse2)
    (fun s f h => ⟨loadTableInv_occIndep r₀ pubMem s f h.1, hYeq s _ rfl rfl h.2⟩)
    (P := AccRegsOk) (fun s h => hP s h.1 h.2)
    (fun s h => ⟨loadTableInv_see r₀ pubMem _ s h.1, hYsee s h.2⟩)
    (fun s h hspe => absurd hspe (by rw [h.1.noSPE]; decide))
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
      exact memReadP_spairAtE_dischargedY hYeq hYup hctl hsee va
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
        (Impl.Forms.LoadStore.LdpOffset.tc x) hn acc hacc hs'
        (hva ▸ haligned s₁' hs'.2.1.1 hs'.2.1.2) (hva₂ ▸ haligned s₂' hs'.2.2.1 hs'.2.2.2))
    hexc hundef hRn
    (fun v s h => ⟨loadTableInv_writeX64 r₀ pubMem x.Rt v s h.1, hY1 v s h.2⟩)
    (fun v s h => ⟨loadTableInv_writeX64 r₀ pubMem x.Rt2 v s h.1, hY2 v s h.2⟩)
    hhalt hready hnoerr

end IsaWitness.Release.TwoRun
