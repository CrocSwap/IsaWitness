/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadProofP
public import IsaWitness.Release.TwoRun.MemReadDecodeP
public import IsaWitness.Release.Export.TwoRunLoadDischargedNs
public import IsaWitness.ModelIface.Step.Export.L6MappedLoad

/-!
# [X] `Release.Export.TwoRunLoadDischargedP`: non-vacuous `r`-restricted discharged load & LDP rules

Add-only non-vacuous replacement for `TwoRunLoadDischarged` / `TwoRunLoadDischargedNs` /
`TwoRunLdpDischarged` (fixing the Reviewer-2 / btypenext HIGH vacuity finding where unconstrained
`r : Regs` made `AlignedInScopeAt` and `PairAlignedInScopeAt` unsatisfiable at every state).

Exports:
* `AccRegsOk`, `AlignedInScopeAtP`, `PairAlignedInScopeAtP`,
  `memRead_spairAtE_dischargedP`, `memRead_two_spairAtE_dischargedP`,
  `memReadP_spairAtE_dischargedP`,
  `spair_loadU_at_ns_P`, `sloadU_decode_pair_at_ns_P`,
  `spairE_pairLoadProg_at_ns_P`, `sldpOffset_decode_pair_at_ns_P`.
* `ldrImmU_twoRunFull_discharged_ns_P`, `ldrbImmU_twoRunFull_discharged_ns_P`,
  `ldrhImmU_twoRunFull_discharged_ns_P`, `ldrsbImmU_twoRunFull_discharged_ns_P`,
  `ldrshImmU_twoRunFull_discharged_ns_P`, `ldrswImmU_twoRunFull_discharged_ns_P`,
  `ldpOffset_twoRunFull_discharged_ns_P`.
* D2049 concrete EL2&0 non-vacuity witnesses: `accRegsOk_start`,
  `alignedInScopeAtP_nonvacuous`, `pairAlignedInScopeAtP_nonvacuous`.

WARNING (`hexc` vacuous at EL0 labels, D2049): the `hexc` premise in `sloadU_decode_pair_at_ns_P`,
`sldpOffset_decode_pair_at_ns_P`, and the 7 discharged `_ns_P` rules is unsatisfiable at every EL0
`r0` (`LoadTableInv r0` pins `PSTATE.EL = EL0` via `SysBaseline r0`, while `spAlignmentFault`
leaves EL0). For LDP (`Rn ≠ 31`), superseded by `Release.Export.TwoRunCycleLdpX` (`spairWX`); see
`docs/ct/CT0-O9B-LDP-HEXC.md`. LDR (`sloadU`): no `Rn ≠ 31` replacement yet; open.
-/

public section
namespace IsaWitness.Release.Export.TwoRunLoadDischargedP
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepLoadStoreSingle IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

export IsaWitness.Release.TwoRun
  (AccRegsOk AlignedInScopeAtP PairAlignedInScopeAtP
   memRead_spairAtE_dischargedP memRead_two_spairAtE_dischargedP memReadP_spairAtE_dischargedP
   spair_loadU_at_ns_P sloadU_decode_pair_at_ns_P
   spairE_pairLoadProg_at_ns_P sldpOffset_decode_pair_at_ns_P)

private theorem loadU_discharged_ns_P {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (Ex : Impl.BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = Impl.BtiStep.cases Ex see ks) (Rn Rt : d.Fields → BitVec 5)
    (dsz : d.Fields → Nat) (offset : d.Fields → BitVec 64)
    (hE : ∀ x, ∃ b c, Ex.prog x = Impl.LdstKit.loadUProg (dsz x) b c (Rn x) (Rt x) (offset x))
    (hsz : ∀ x, Impl.LdstKit.dbytes (dsz x) = 1 ∨ Impl.LdstKit.dbytes (dsz x) = 2 ∨
      Impl.LdstKit.dbytes (dsz x) = 4 ∨ Impl.LdstKit.dbytes (dsz x) = 8)
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (haccRegs : ∀ s, LoadTableInv r₀ pubMem s → AccRegsOk s.regs)
    (real : Type) [SailReal real] (pc : Int) (x : d.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady f s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAtP ((if (Rn x).toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 (Rn x) s.regs) + offset x)
        (Impl.LdstKit.dbytes (dsz x)) (Rn x != 31#5) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady f))
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp (Rt x))).pub pubMem cardInv := by
  let S : SLab := ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
  refine twoRunStepFullP_of_spairE_cardInv (S := S) (E := FaultPostRel pubMem)
    (S' := S.drop (Impl.LdstKit.xFp (Rt x))) hcard hcard_step (pc_pub_xFp hpc _)
    (sReadyPub_of_readyPub hready) ?_
  intro s s' hu hu' hs
  refine sloadU_decode_pair_at_ns_P (P := AccRegsOk) (hP := haccRegs) d hl hstep Ex see ks hc
    Rn Rt dsz offset hE
    (fun _ _ h => faultPostRel_of_slow h) hf hsys (Or.inr fun s h => h.noSPE)
    (loadTableInv_occIndep r₀ pubMem)
    (loadTableInv_see r₀ pubMem see)
    (fun u hu htrue => absurd (hu.noSPE.symm.trans htrue) (by decide))
    real x ?_ hexc hundef hRn (loadTableInv_writeX64 r₀ pubMem (Rt x)) pc hu hu' hs
  intro va acc hacc u u' huu hva
  have hRnEq : (if (Rn x).toNat = 31 then u.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u.regs) =
      (if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs) := by
    split
    · exact Forms.TwoRun.sp_agree_ns (fun l hl => huu.1.regs l (hsys l hl))
    · exact Forms.TwoRun.rd64_low hRn u u' huu.1
  have hva' : va = (if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs) + offset x := hva.trans (by rw [hRnEq])
  exact memRead_spairAtE_dischargedP hctl hsee va (Impl.LdstKit.dbytes (dsz x)) (Rn x != 31#5)
    (hsz x) acc hacc huu (hva ▸ haligned u huu.2.1) (hva' ▸ haligned u' huu.2.2)

section Single
variable (pub : List Loc) (pubMem : Nat → Prop) (r₀ : Regs) (cardInv : State → Prop)
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
  (hsee : Loc.bInt .SEE ∈ pub)
  (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
  (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
  (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (haccRegs : ∀ s, LoadTableInv r₀ pubMem s → AccRegsOk s.regs)
  (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
    ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
    ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
    (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
  (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hsee hsys hctl hcard haccRegs hexc hundef

/-- `LdrImmU` (`LDR` unsigned offset, 32/64-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrImmU_twoRunFull_discharged_ns_P
    (x : Impl.Forms.LoadStore.LdrImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns_P Impl.Forms.LoadStore.LdrImmU.data rfl step_LdrImmU
    Impl.Forms.LoadStore.LdrImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrImmU.dsz Impl.Forms.LoadStore.LdrImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun x => by
      unfold Impl.Forms.LoadStore.LdrImmU.dsz Impl.LdstKit.dbytes
      split <;> decide)
    hf hpc hsee hsys hctl hcard haccRegs real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrbImmU` (`LDRB` unsigned offset, 8-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrbImmU_twoRunFull_discharged_ns_P
    (x : Impl.Forms.LoadStore.LdrbImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrbImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrbImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrbImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrbImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrbImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrbImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns_P Impl.Forms.LoadStore.LdrbImmU.data rfl step_LdrbImmU
    Impl.Forms.LoadStore.LdrbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrbImmU.dsz Impl.Forms.LoadStore.LdrbImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrbImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard haccRegs real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrhImmU` (`LDRH` unsigned offset, 16-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrhImmU_twoRunFull_discharged_ns_P
    (x : Impl.Forms.LoadStore.LdrhImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrhImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrhImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrhImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrhImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrhImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrhImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrhImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns_P Impl.Forms.LoadStore.LdrhImmU.data rfl step_LdrhImmU
    Impl.Forms.LoadStore.LdrhImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrhImmU.dsz Impl.Forms.LoadStore.LdrhImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrhImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard haccRegs real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrsbImmU` (`LDRSB` unsigned offset, signed 8-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrsbImmU_twoRunFull_discharged_ns_P
    (x : Impl.Forms.LoadStore.LdrsbImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrsbImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrsbImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrsbImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrsbImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrsbImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrsbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrsbImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns_P Impl.Forms.LoadStore.LdrsbImmU.data rfl step_LdrsbImmU
    Impl.Forms.LoadStore.LdrsbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrsbImmU.dsz Impl.Forms.LoadStore.LdrsbImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrsbImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard haccRegs real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrshImmU` (`LDRSH` unsigned offset, signed 16-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrshImmU_twoRunFull_discharged_ns_P
    (x : Impl.Forms.LoadStore.LdrshImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrshImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrshImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrshImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrshImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrshImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrshImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrshImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns_P Impl.Forms.LoadStore.LdrshImmU.data rfl step_LdrshImmU
    Impl.Forms.LoadStore.LdrshImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrshImmU.dsz Impl.Forms.LoadStore.LdrshImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrshImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard haccRegs real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrswImmU` (`LDRSW` unsigned offset, signed 32-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrswImmU_twoRunFull_discharged_ns_P
    (x : Impl.Forms.LoadStore.LdrswImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrswImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrswImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrswImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrswImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrswImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrswImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrswImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns_P Impl.Forms.LoadStore.LdrswImmU.data rfl step_LdrswImmU
    Impl.Forms.LoadStore.LdrswImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrswImmU.dsz Impl.Forms.LoadStore.LdrswImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrswImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard haccRegs real pc x hcard_step haligned hexc hundef hready hRn


end Single

/-- `LdpOffset` (`LDP` 32/64-bit signed offset): discharged `TwoRunStepFullP` dropping both
`xFp x.Rt` and `xFp x.Rt2` from `pub`, without `MemReadPair`, with `SPESampleSubclass` not required
public. -/
theorem ldpOffset_twoRunFull_discharged_ns_P
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (haccRegs : ∀ s, LoadTableInv r₀ pubMem s → AccRegsOk s.regs)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdpOffset.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      PairAlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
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
      sldpOffset_decode_pair_at_ns_P (P := AccRegsOk) (hP := haccRegs) step_LdpOffset
        (fun _ _ h => faultPostRel_of_slow h) hf hsys (Or.inr fun s h => h.noSPE)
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
            · have hsp := sp_agree_ns (fun l hl => hs'.1.regs l (hsys l hl))
              rw [hsp]
            · rw [rd64_low hRn s₁' s₂' hs'.1]
          exact memReadP_spairAtE_dischargedP hctl hsee va
            (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
            (Impl.Forms.LoadStore.LdpOffset.tc x) hn acc hacc hs'
            (hva ▸ haligned s₁' hs'.2.1) (hva₂ ▸ haligned s₂' hs'.2.2))
        hexc hundef hRn
        (fun v s h => loadTableInv_writeX64 r₀ pubMem x.Rt v s h)
        (fun v s h => loadTableInv_writeX64 r₀ pubMem x.Rt2 v s h)
        pc hu₁ hu₂ hs)


/-! ## D2049 Concrete Non-Vacuity Witnesses (EL2&0 mapped page at `VA 0#64 → PA 0x20000`) -/

section Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config loadAcc loadScope load_leaf
  start_mem start_get lookup)

/-- Concrete EL2&0 witness: `start.regs` satisfies `AccRegsOk`
(`security0 = SS_NonSecure ∧ tmeFlag = false`). -/
theorem accRegsOk_start : AccRegsOk start.regs := by
  refine ⟨?_, ?_⟩
  · unfold Mem.security0
    have h1 : featureAt start.regs .FEAT_RME = false := by decide +kernel
    have h2 : Regime.haveEL start.regs EL3 = true := by unfold Regime.haveEL; decide +kernel
    have h3 : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get start.regs) = 1#1 := by decide +kernel
    simp only [h1, h2, h3]; rfl
  · unfold Mem.tmeFlag; decide +kernel

private theorem accGPR0_accessOf_eq_loadAcc (tag : Bool) (D : AccessDescriptor) (r : Regs) :
    accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true = accessOf loadAcc true := by
  simp [accessOf, Mem.accGPR0, Mem.accGPR, loadAcc,
    IsaWitness.ModelIface.Step.Leak.L3A.Mapped.storeAcc]
  decide

private theorem inScope_start_accGPR0 (tag : Bool) (D : AccessDescriptor) (r : Regs)
    (hrOk : AccRegsOk r) :
    InScope start 0#64 (Mem.accGPR0 .MemOp_LOAD false false tag D r) config where
  cfg := loadScope.cfg
  el0 := rfl
  nonsecure := hrOk.1
  kind := .inl rfl
  plain := ⟨hrOk.2, rfl, rfl, rfl, rfl, rfl⟩
  s1on := loadScope.s1on
  execEL0 := loadScope.execEL0
  aarch64 := loadScope.aarch64
  aa64el0 := loadScope.aa64el0
  noA32 := loadScope.noA32
  curSS := by
    have hss : (Mem.accGPR0 .MemOp_LOAD false false tag D r).ss = loadAcc.ss := hrOk.1
    rw [hss]; exact loadScope.curSS
  noSPE := loadScope.noSPE
  debugQuiet := loadScope.debugQuiet
  descMem := by
    intro a ha
    rw [accGPR0_accessOf_eq_loadAcc] at ha
    exact loadScope.descMem a ha

private theorem start_pa_ram_backed (n : Nat) (hn : n ≤ 8) :
    (∀ i < n, isMMIO (0x20000 + i) = false) ∧ 0x20000 + n ≤ 2 ^ 56 ∧
    (∀ i < n, (start.mem.get? (0x20000 + i)).isSome = true) := by
  have h16 : ∀ i < 8, isMMIO (0x20000 + i) = false ∧ (lookup (0x20000 + i)).isSome = true := by
    intro i hi
    have hmem : i ∈ List.range 8 := List.mem_range.mpr hi
    have hall : (List.range 8).all (fun k =>
        !isMMIO (0x20000 + k) && (lookup (0x20000 + k)).isSome) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall i hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact hk
  refine ⟨fun i hi => (h16 i (Nat.lt_of_lt_of_le hi hn)).1, by omega, fun i hi => ?_⟩
  rw [start_get]
  exact (h16 i (Nat.lt_of_lt_of_le hi hn)).2

/-- D2049 concrete non-vacuity witness: `AlignedInScopeAtP 0#64 8 false start` holds
(whereas the deprecated unconstrained-`r` `AlignedInScopeAt` is false at every state). -/
theorem alignedInScopeAtP_nonvacuous : AlignedInScopeAtP 0#64 8 false start := by
  refine ⟨by decide, fun D r hrOk => ?_⟩
  refine ⟨config, inScope_start_accGPR0 false D r hrOk, fun alt halt pa a g p hok => ?_⟩
  rw [accGPR0_accessOf_eq_loadAcc] at halt
  obtain ⟨⟨a', g', p', hpa⟩, hupd⟩ := load_leaf halt
  rw [hpa] at hok; cases hok; rw [hupd]
  simpa [applyUpdate] using start_pa_ram_backed 8 (by omega)

/-- D2049 concrete non-vacuity witness: `PairAlignedInScopeAtP 0#64 8 false start` holds
(whereas the deprecated unconstrained-`r` `PairAlignedInScopeAt` is false at every state). -/
theorem pairAlignedInScopeAtP_nonvacuous : PairAlignedInScopeAtP 0#64 8 false start := by
  refine ⟨by decide, fun D r hrOk => ⟨fun _ => ?_, fun hnot => ?_⟩⟩
  · refine ⟨config, inScope_start_accGPR0 false D r hrOk, fun alt halt pa a g p hok => ?_⟩
    rw [accGPR0_accessOf_eq_loadAcc] at halt
    obtain ⟨⟨a', g', p', hpa⟩, hupd⟩ := load_leaf halt
    rw [hpa] at hok; cases hok; rw [hupd]
    simpa [applyUpdate] using start_pa_ram_backed 8 (by omega)
  · exfalso
    exact hnot (IsaWitness.Std.Mem.Store.inQuantity16_of_aligned
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (by unfold IsaWitness.Std.Mem.Store.isAligned; decide))


/-- `start` extended with 8 more backed RAM bytes at `0x20008..0x2000f` (all `none` in `start`,
hence automatically disjoint from every page-table byte by `loadScope.descMem`), witnessing
16-byte `LDP` at `VA 0#64 → PA 0x20000`. -/
noncomputable def start16 : State :=
  { start with mem := (List.range 8).foldl (fun m i => m.insert (0x20008 + i) 0#8) start.mem }

private theorem foldl_insert8_get?_of_not_mem (m : Std.ExtHashMap Nat (BitVec 8))
    (xs : List Nat) (a : Nat) (h : ∀ i ∈ xs, 0x20008 + i ≠ a) :
    (xs.foldl (fun m i => m.insert (0x20008 + i) 0#8) m).get? a = m.get? a := by
  induction xs generalizing m with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun i hi => h i (List.Mem.tail x hi))]
    have hne : 0x20008 + x ≠ a := h x (List.Mem.head rest)
    simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, hne]

private theorem foldl_insert8_get?_of_mem (m : Std.ExtHashMap Nat (BitVec 8))
    (xs : List Nat) (k : Nat) (hk : k ∈ xs) :
    ((xs.foldl (fun m i => m.insert (0x20008 + i) 0#8) m).get? (0x20008 + k)).isSome = true := by
  induction xs generalizing m with
  | nil => cases hk
  | cons x rest ih =>
    simp only [List.foldl_cons]
    cases hk with
    | head =>
      by_cases hmem : k ∈ rest
      · exact ih _ hmem
      · rw [foldl_insert8_get?_of_not_mem _ _ _ (fun i hi e => hmem (by
          have : i = k := by omega
          subst this; exact hi))]
        simp [Std.ExtHashMap.get?_eq_getElem?]
    | tail _ htail => exact ih _ htail

private theorem start_none_hi8 : ∀ k < 8, start.mem.get? (0x20008 + k) = none := by
  intro k hk
  rw [start_get]
  have hall : (List.range 8).all (fun j => (lookup (0x20008 + j)).isNone) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  exact Option.isNone_iff_eq_none.mp h

private theorem start16_mem_of_some {a : Nat} (h : (start.mem.get? a).isSome = true) :
    start16.mem.get? a = start.mem.get? a := by
  unfold start16
  refine foldl_insert8_get?_of_not_mem start.mem (List.range 8) a fun i hi heq => ?_
  have hn := start_none_hi8 i (List.mem_range.mp hi)
  rw [heq] at hn; rw [hn] at h; cases h

private theorem start16_pa_backed16 :
    (∀ i < 16, isMMIO (0x20000 + i) = false) ∧ 0x20000 + 16 ≤ 2 ^ 56 ∧
    (∀ i < 16, (start16.mem.get? (0x20000 + i)).isSome = true) := by
  have hmmio : ∀ k < 16, isMMIO (0x20000 + k) = false := by
    intro k hk
    have hall : (List.range 16).all (fun j => !isMMIO (0x20000 + j)) = true := by decide +kernel
    have h := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    simpa using h
  refine ⟨hmmio, by omega, fun i hi => ?_⟩
  by_cases hlt : i < 8
  · have h8 := (start_pa_ram_backed 8 (by omega)).2.2 i hlt
    rw [start16_mem_of_some h8]; exact h8
  · have hk : i - 8 < 8 := by omega
    have heq : 0x20000 + i = 0x20008 + (i - 8) := by omega
    rw [heq]
    exact foldl_insert8_get?_of_mem start.mem (List.range 8) (i - 8) (List.mem_range.mpr hk)

/-- D2049 concrete non-vacuity witness (16-byte in-quantity `LDP` at `VA 0#64 → PA 0x20000`,
covering X-register pair width `n = 16`). Note: `start16` witnesses the `inQuantity16` branch
at `n = 16`; the half-split branch (`¬inQuantity16`) uses the same `AccRegsOk`-guarded `InScope`
on each 8-byte half. -/
theorem pairAlignedInScopeAtP_nonvacuous16 : PairAlignedInScopeAtP 0#64 16 false start16 := by
  have htr : translate config (memOf start16) (accessOf loadAcc true) 0#64 =
      translate config (memOf start) (accessOf loadAcc true) 0#64 := by
    refine IsaWitness.Std.Translate.readSetLocal config (accessOf loadAcc true) 0#64
      (memOf start) (memOf start16)
      fun a ha i hi => ?_
    have hsome := (loadScope.descMem a ha i hi).1
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      start16_mem_of_some hsome]
  refine ⟨by decide, fun D r hrOk => ⟨fun _ => ?_, fun hnot => ?_⟩⟩
  · refine ⟨config, ?_, fun alt halt pa a g p hok => ?_⟩
    · letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
      exact IsaWitness.Std.Mem.Store.inScope_transport
        (inScope_start_accGPR0 false D r hrOk) rfl
        (by rw [accGPR0_accessOf_eq_loadAcc, htr])
        (fun x hx => by rw [start16_mem_of_some hx]; exact hx)
    · rw [accGPR0_accessOf_eq_loadAcc, htr] at halt
      obtain ⟨⟨_, _, _, hpa⟩, hupd⟩ := load_leaf halt
      rw [hpa] at hok; cases hok; rw [hupd]
      simpa [applyUpdate] using start16_pa_backed16
  · exfalso
    exact hnot (IsaWitness.Std.Mem.Store.inQuantity16_of_aligned
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (by unfold IsaWitness.Std.Mem.Store.isAligned; decide))

end Witness

end IsaWitness.Release.Export.TwoRunLoadDischargedP
