/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadProof
public import IsaWitness.Release.TwoRun.LoadWitness
import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepLoadStoreSingle

/-!
# [X] `Release.Export.TwoRunLoadDischarged`: discharged two-run rules for aligned GPR loads (D1678)

Full Grades single-step contracts (`TwoRunStepFullP`, including progress equivalence across both
normal-return and translation-fault outcomes) for the model's decoder on all six unsigned-offset
GPR load forms (**`LDR`, `LDRB`, `LDRH`, `LDRSB`, `LDRSH`, `LDRSW`**), with the open
`MemReadPair` / `SMemReadPair` obligation **DISCHARGED** from the Sail model via
`Release.TwoRun.memRead_spairAtE_discharged` and `Release.TwoRun.tablesPublic_applyUpdate`.

## Explicit Configuration & Scope Premises (MED-2)
Every premise is an explicit hypothesis (zero axioms, zero new trust premises):
* **Alignment & width**: aligned EL0 GPR data loads (`isAligned va n = true`, `n ∈ {1, 2, 4, 8}`).
  Unaligned loads on Normal memory (`isAligned va n = false`) are **excluded** from this claim.
* **Translation regime & walk controls** (in `LoadTableInv r₀ pubMem`):
  - `Regime_EL20` (VHE host: `runVal (TranslationRegime EL0) = some .Regime_EL20`),
  - `__tlb_enabled = false`,
  - `MDSCR_EL1.MDE = 0`, `EDSCR.HDE = 0`,
  - `FEAT_RME = false`,
  - `SPESampleInFlight = false`,
  - `MemPremises` (`FEAT_LSE2 = true`, `FEAT_MTE2 = false`, alignment checking off),
  - uniform walk endianness (`eeUniform`),
  - `TablesPublic pubMem` (all page-table walk bytes in `pubMem`; preserved across hardware AF/DBM
    descriptor updates by `tablesPublic_applyUpdate`).
* **Fault-branch premises (MED-1a)**: `DataAbortReady` (`CycleExecReady`, `EntryLivenessConfig`,
  `FEAT_TME = false`, `FEAT_NV2 = false`, `__ThisInstrEnc ≠ .__T16`), plus `AlignedInScopeAt`
  (normal-return alternatives target backed non-MMIO RAM; translation-fault alternatives are
  discharged via `AArch64_Abort` -> `.error (.User (.Error_ExceptionTaken ()))` with equal
  `FaultRecord`, equal erased events, and preserved `pubMem` byte agreement).
* **Remaining non-`Mem_read` premises**: `hexc` (`spAlignmentFault`), `hundef` (`SUndefPair`),
  `hready` (`ReadyPub`), `hcard` / `hcard_step` (ClaimCard invariant `cardInv`), and public
  registers (`FeatureImpl`, `_PC`, `SEE`, `LdstKit.sysReads`, `ArchFacts.translationControlLocs`,
  and base register `Rn`).
* **Claim condition `CC-TR-UNKNOWN`** (`Std.TwoRun.OraclePublic`): UNKNOWN values are drawn from
  the same public choice state in both runs.
* **Fault-branch `SLow` gap (WS4 MED-1 / O6)**: `FaultSLowPair` (re-exported below) names the
  explicit `OPEN` obligation needed only for Phase C CT joins past a resolved Data Abort
  (single-step `TwoRunStepFullP` is unaffected).
* **Unconditional non-vacuity (WS4 MED-2 / O7)**: `el20State_distinct_secret_pair` (below)
  constructs an unconditional concrete GB10 VHE EL20 state pair (`X0` differing)
  satisfying `EdscrFixed ∧ NoBti ∧ LoadTableInv`; `loadTableInv_distinct_secret_witness` lifts any
  arbitrary `NoBti ∧ LoadTableInv` witness.
-/

public section
-- DEPRECATED (vacuous: uses `AlignedInScopeAt`); use `Release.Export.TwoRunLoadDischargedP`.
namespace IsaWitness.Release.Export.TwoRunLoadDischarged
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepLoadStoreSingle
set_option autoImplicit false

export IsaWitness.Release.TwoRun (LoadTableInv SysBaseline AlignedInScopeAt FaultPostRel
  memRead_spairAtE_discharged loadTableInv_distinct_secret_witness FaultSLowPair
  el20State_edscr_fixed
  el20State_noBti_loadTableInv el20State_distinct_secret_pair)

private theorem loadU_discharged {f : Form} (d : FormData f) (hl : d.lawful = false)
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
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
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
  refine sloadU_decode_pair_at d hl hstep Ex see ks hc Rn Rt dsz offset hE
    (fun _ _ h => faultPostRel_of_slow h) hf hsys (loadTableInv_occIndep r₀ pubMem)
    (loadTableInv_see r₀ pubMem see)
    (fun u hu htrue => absurd (hu.noSPE.symm.trans htrue) (by decide))
    real x ?_ hexc hundef hRn (loadTableInv_writeX64 r₀ pubMem (Rt x)) pc hu hu' hs
  intro va acc hacc u u' huu hva
  have hRnEq : (if (Rn x).toNat = 31 then u.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u.regs) =
      (if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs) := by
    split
    · exact (Forms.TwoRun.sysEq_of_sys (fun l hl => huu.1.regs l (hsys l hl))).sp
    · exact Forms.TwoRun.rd64_low hRn u u' huu.1
  have hva' : va = (if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs) + offset x := hva.trans (by rw [hRnEq])
  exact memRead_spairAtE_discharged hctl hsee va (Impl.LdstKit.dbytes (dsz x)) (Rn x != 31#5)
    (hsz x) acc hacc huu (hva ▸ haligned u huu.2.1) (hva' ▸ haligned u' huu.2.2)

variable (pub : List Loc) (pubMem : Nat → Prop) (r₀ : Regs) (cardInv : State → Prop)
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
  (hsee : Loc.bInt .SEE ∈ pub)
  (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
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
`MemReadPair`. -/
theorem ldrImmU_twoRunFull_discharged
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
  loadU_discharged Impl.Forms.LoadStore.LdrImmU.data rfl step_LdrImmU
    Impl.Forms.LoadStore.LdrImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrImmU.dsz Impl.Forms.LoadStore.LdrImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun x => by
      unfold Impl.Forms.LoadStore.LdrImmU.dsz Impl.LdstKit.dbytes
      split <;> decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrbImmU` (`LDRB` unsigned offset, 8-bit): discharged `TwoRunStepFullP` without
`MemReadPair`. -/
theorem ldrbImmU_twoRunFull_discharged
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
  loadU_discharged Impl.Forms.LoadStore.LdrbImmU.data rfl step_LdrbImmU
    Impl.Forms.LoadStore.LdrbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrbImmU.dsz Impl.Forms.LoadStore.LdrbImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrbImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrhImmU` (`LDRH` unsigned offset, 16-bit): discharged `TwoRunStepFullP` without
`MemReadPair`. -/
theorem ldrhImmU_twoRunFull_discharged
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
  loadU_discharged Impl.Forms.LoadStore.LdrhImmU.data rfl step_LdrhImmU
    Impl.Forms.LoadStore.LdrhImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrhImmU.dsz Impl.Forms.LoadStore.LdrhImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrhImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrsbImmU` (`LDRSB` unsigned offset, signed 8-bit): discharged `TwoRunStepFullP` without
`MemReadPair`. -/
theorem ldrsbImmU_twoRunFull_discharged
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
  loadU_discharged Impl.Forms.LoadStore.LdrsbImmU.data rfl step_LdrsbImmU
    Impl.Forms.LoadStore.LdrsbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrsbImmU.dsz Impl.Forms.LoadStore.LdrsbImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrsbImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrshImmU` (`LDRSH` unsigned offset, signed 16-bit): discharged `TwoRunStepFullP` without
`MemReadPair`. -/
theorem ldrshImmU_twoRunFull_discharged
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
  loadU_discharged Impl.Forms.LoadStore.LdrshImmU.data rfl step_LdrshImmU
    Impl.Forms.LoadStore.LdrshImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrshImmU.dsz Impl.Forms.LoadStore.LdrshImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrshImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

/-- `LdrswImmU` (`LDRSW` unsigned offset, signed 32-bit): discharged `TwoRunStepFullP` without
`MemReadPair`. -/
theorem ldrswImmU_twoRunFull_discharged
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
  loadU_discharged Impl.Forms.LoadStore.LdrswImmU.data rfl step_LdrswImmU
    Impl.Forms.LoadStore.LdrswImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
    Impl.Forms.LoadStore.LdrswImmU.dsz Impl.Forms.LoadStore.LdrswImmU.offset
    (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by unfold Impl.Forms.LoadStore.LdrswImmU.dsz Impl.LdstKit.dbytes; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hready hRn

end IsaWitness.Release.Export.TwoRunLoadDischarged
