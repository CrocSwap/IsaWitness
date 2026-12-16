/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLoadDischarged
public import IsaWitness.Release.Export.TwoRunLdpDischarged
import IsaWitness.Forms.Export.TwoRun

/-!
# `Release.Export.TwoRunLoadDischargedNs`: the discharged load rules without `SPESampleSubclass`

The discharged `TwoRunStepFullP` rules of `Release.Export.TwoRunLoadDischarged` (the six
unsigned-offset GPR loads) and `Release.Export.TwoRunLdpDischarged` (`LdpOffset`), restated
(`*_ns`) with `Forms.TwoRun.sysReadsNs` public in place of all of `LdstKit.sysReads`:
`SPESampleSubclass` may stay secret, as the C6 cycle frame needs (it is in `CycleAmbient`;
reviewer-2 `r2_amb_clash`). The SPE tail is handled by `LoadTableInv.noSPE`
(`SpeIdle := Or.inr`), through the `_ns` S-layer rules of `Forms.TwoRun.SysNs`. Every other
premise is as in the originals, which are unchanged. `Release.TwoRun.cyclePub` satisfies these
public premises together with the cycle frame's (`cyclePub_joint`).
-/

public section
namespace IsaWitness.Release.Export.TwoRunLoadDischargedNs
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepLoadStoreSingle IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

private theorem loadU_discharged_ns {f : Form} (d : FormData f) (hl : d.lawful = false)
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
    (real : Type) [SailReal real] (pc : Int) (x : d.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady f s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if (Rn x).toNat = 31 then s.regs.SP_EL0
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
  refine sloadU_decode_pair_at_ns d hl hstep Ex see ks hc Rn Rt dsz offset hE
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
  exact memRead_spairAtE_discharged hctl hsee va (Impl.LdstKit.dbytes (dsz x)) (Rn x != 31#5)
    (hsz x) acc hacc huu (hva ▸ haligned u huu.2.1) (hva' ▸ haligned u' huu.2.2)

section Single
variable (pub : List Loc) (pubMem : Nat → Prop) (r₀ : Regs) (cardInv : State → Prop)
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
  (hsee : Loc.bInt .SEE ∈ pub)
  (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
  (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
  (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
  (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
    ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
    ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
    (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
  (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hsee hsys hctl hcard hexc hundef

/-- `LdrImmU` (`LDR` unsigned offset, 32/64-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrImmU_twoRunFull_discharged_ns
    (x : Impl.Forms.LoadStore.LdrImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns Impl.Forms.LoadStore.LdrImmU.data rfl step_LdrImmU
    Impl.Forms.LoadStore.LdrImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrImmU.dsz Impl.Forms.LoadStore.LdrImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun x => by
      unfold Impl.Forms.LoadStore.LdrImmU.dsz Impl.LdstKit.dbytes
      split <;> decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrbImmU` (`LDRB` unsigned offset, 8-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrbImmU_twoRunFull_discharged_ns
    (x : Impl.Forms.LoadStore.LdrbImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrbImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrbImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrbImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrbImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrbImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrbImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns Impl.Forms.LoadStore.LdrbImmU.data rfl step_LdrbImmU
    Impl.Forms.LoadStore.LdrbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrbImmU.dsz Impl.Forms.LoadStore.LdrbImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrbImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrhImmU` (`LDRH` unsigned offset, 16-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrhImmU_twoRunFull_discharged_ns
    (x : Impl.Forms.LoadStore.LdrhImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrhImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrhImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrhImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrhImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrhImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrhImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrhImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns Impl.Forms.LoadStore.LdrhImmU.data rfl step_LdrhImmU
    Impl.Forms.LoadStore.LdrhImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrhImmU.dsz Impl.Forms.LoadStore.LdrhImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrhImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrsbImmU` (`LDRSB` unsigned offset, signed 8-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrsbImmU_twoRunFull_discharged_ns
    (x : Impl.Forms.LoadStore.LdrsbImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrsbImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrsbImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrsbImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrsbImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrsbImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrsbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrsbImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns Impl.Forms.LoadStore.LdrsbImmU.data rfl step_LdrsbImmU
    Impl.Forms.LoadStore.LdrsbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrsbImmU.dsz Impl.Forms.LoadStore.LdrsbImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrsbImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrshImmU` (`LDRSH` unsigned offset, signed 16-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrshImmU_twoRunFull_discharged_ns
    (x : Impl.Forms.LoadStore.LdrshImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrshImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrshImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrshImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrshImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrshImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrshImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrshImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns Impl.Forms.LoadStore.LdrshImmU.data rfl step_LdrshImmU
    Impl.Forms.LoadStore.LdrshImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrshImmU.dsz Impl.Forms.LoadStore.LdrshImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrshImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrswImmU` (`LDRSW` unsigned offset, signed 32-bit): discharged `TwoRunStepFullP` without
`MemReadPair`, with `SPESampleSubclass` not required public. -/
theorem ldrswImmU_twoRunFull_discharged_ns
    (x : Impl.Forms.LoadStore.LdrswImmU.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrswImmU.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrswImmU.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrswImmU.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrswImmU.dsz x)) (x.Rn != 31#5) s)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrswImmU.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrswImmU.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrswImmU.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  loadU_discharged_ns Impl.Forms.LoadStore.LdrswImmU.data rfl step_LdrswImmU
    Impl.Forms.LoadStore.LdrswImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrswImmU.dsz Impl.Forms.LoadStore.LdrswImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrswImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn


end Single

/-- `LdpOffset` (`LDP` 32/64-bit signed offset): discharged `TwoRunStepFullP` dropping both
`xFp x.Rt` and `xFp x.Rt2` from `pub`, without `MemReadPair`, with `SPESampleSubclass` not required
public. -/
theorem ldpOffset_twoRunFull_discharged_ns
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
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
      sldpOffset_decode_pair_at_ns step_LdpOffset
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
          exact memReadP_spairAtE_discharged hctl hsee va
            (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
            (Impl.Forms.LoadStore.LdpOffset.tc x) hn acc hacc hs'
            (hva ▸ haligned s₁' hs'.2.1) (hva₂ ▸ haligned s₂' hs'.2.2))
        hexc hundef hRn
        (fun v s h => loadTableInv_writeX64 r₀ pubMem x.Rt v s h)
        (fun v s h => loadTableInv_writeX64 r₀ pubMem x.Rt2 v s h)
        pc hu₁ hu₂ hs)

end IsaWitness.Release.Export.TwoRunLoadDischargedNs
