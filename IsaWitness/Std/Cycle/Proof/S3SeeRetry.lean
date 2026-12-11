/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
public import IsaWitness.Std.Forms.System.Hint
public import IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.Forms.System.ImmediateComplete
public import IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixedForms
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Proof.S3Parts

/-!
# S3 SEE-Retry Resolution (`PartSeeRetry` draft for Doug sign-off)

Proves the `Error_See` retry transition for `__DecodeExecute` and instantiates it for all 3
shadowing families in `allForms` where a classified form raises `Error_See` on a shadowed word:

1. **PAC hints**: `Forms.System.Hint` (`seeIndex = 104`) → `pacia_hint` / `pacib_hint` / `xpac_hint` (`seeFloor = some 104`)
2. **`XAFLAG` / `AXFLAG`**: `Forms.System.ImmediateComplete` (`seeIndex = 703`) → `xaflag` (`seeFloor = some 703`)
3. **`asimdimm`**: `Forms.ScalarFP.SimdScaledToFixedForms` (`seeIndex = 339`) → `fmov_advsimd_aarch64_instrs_vector_fp16_movi` (`seeFloor = some 339`)

Also proves `s3_seeRetry_sat`: non-vacuous witness on `execInv_pilot` exercising `Hint` on `PACIASP`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 4096

public section

private theorem see_frames (k : Int) :
    Footprint.Frames [.bInt .SEE] (Register.SEE.set k) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.SEE, Regs.ref_Int]
  congr 1
  funext j
  by_cases hj : j = .SEE
  · subst hj; simp only [RegMap.set, ↓reduceIte]
  · simp only [RegMap.set, hj, ↓reduceIte]

private theorem see_disj_ready :
    ∀ k ∈ readyLocs, ∀ m ∈ ([.bInt .SEE] : Footprint), UserView.LocAlg.overlap k m = false := by
  decide +kernel

/-- Setting `Register.SEE := k` preserves `CycleExecReady` and `Halted () = .ok false`. -/
theorem seeSet_preserves_execReady (s : IsaWitness.Std.State) (k : Int)
    (hCER : CycleExecReady s) :
    let s1 : IsaWitness.Std.State := { s with regs := Register.SEE.set k s.regs }
    CycleExecReady s1 ∧ Halted () s1 = .ok false s1 := by
  intro s1
  have hCER1 : CycleExecReady s1 :=
    cycleExecReady_frames_disjoint _ _ (see_frames k) s see_disj_ready hCER
  refine ⟨hCER1, ?_⟩
  have hoff := ((cycleExecReady_iff s1).1 hCER1).1.off
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  have hrun := Exception.halted_run s1
  obtain ⟨u, hred, _⟩ := hw s1 ⟨rfl, rfl, rfl, rfl⟩
  have hweq : w = Exception.edscrB s1.regs :=
    (EStateM.Result.ok.inj (hred.symm.trans (Exception.edscr_read_run s1))).1
  subst hweq
  have hhb : Exception.haltedB s1.regs = false := by
    unfold Exception.haltedB
    rcases hst with h1 | h1 <;> simp [h1]
  rwa [hhb] at hrun

/-- Setting `Register.SEE := k` upgrades `UserReady f0 s` to `UserReady f1 s1` whenever
`f1.seeFloor = some k` (or `none`) and `k < f1.seeIndex`. -/
theorem seeSet_userReady {f0 f1 : Form} {s : IsaWitness.Std.State} (k : Int)
    (hU : UserReady f0 s) (hLt : k < f1.seeIndex)
    (hGe : ∀ fl, f1.seeFloor = some fl → fl ≤ k) :
    UserReady f1 { s with regs := Register.SEE.set k s.regs } := by
  refine {
    el0 := hU.el0
    aarch64 := hU.aarch64
    aa64el0 := hU.aa64el0
    seeLt := by simpa [Register.SEE, Regs.ref_Int, RegMap.set] using hLt
    seeGe := fun fl hfl => by simpa [Register.SEE, Regs.ref_Int, RegMap.set] using hGe fl hfl
    noAArch32Above := hU.noAArch32Above
    implementationParameters := hU.implementationParameters
    securityEncoding := hU.securityEncoding
    census := {
      debugResources := hU.census.debugResources
      pmuCounters := hU.census.pmuCounters
      paMax := hU.census.paMax
      zeroBlock := hU.census.zeroBlock
      brbeRecords := hU.census.brbeRecords
      rmeDependencies := hU.census.rmeDependencies
      encoding := {
        res0Walk := hU.census.encoding.res0Walk
        mairEncodings := hU.census.encoding.mairEncodings
        gptConfig := hU.census.encoding.gptConfig
        realmEL2 := hU.census.encoding.realmEL2
      }
    }
  }

/-- General SEE-retry step: if `__DecodeA64` on `w` raises `Error_See` from `sX` to `s1` and `s1` is
not halted, then `__DecodeExecute .__A64 w sX` equals `__DecodeA64` at `s1`. -/
theorem decodeExecute_of_seeRetry (real : Type) [SailReal real] (w : BitVec 32)
    (sX s1 : IsaWitness.Std.State) (e : exception)
    (hnoHalt0 : Halted () sX = .ok false sX)
    (hfirst : (__DecodeA64 (real := real) (BitVec.toNat sX.regs._PC) w : SailM Unit) sX = .error (.User e) s1)
    (hsee : IsSEE e = true)
    (hnoHalt1 : Halted () s1 = .ok false s1) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 :=
  decodeExecute_retry_eq real w sX s1 e hnoHalt0 hfirst hsee hnoHalt1

/-! ## Family 1: PAC hints (`Hint` `seeIndex = 104` → `pacia_hint` / `pacib_hint` / `xpac_hint`) -/

/-- `Hint.body` on `PACIASP` (`CRm = 3#4, op2 = 1#3`) after `SEE := 104` raises `.Error_See "PACIASP"`
and preserves `CycleExecReady` and `Halted () = .ok false`, meeting `pacia_hint`'s `seeFloor = some 104`. -/
theorem hint_paciasp_see_retry (bti : Bool) (s : IsaWitness.Std.State) (hCER : CycleExecReady s) :
    let s1 : IsaWitness.Std.State := { s with regs := Register.SEE.set 104 s.regs }
    (Forms.System.Hint.body bti ⟨3#4, 1#3, by decide⟩).run s1 = .error (.User (.Error_See "PACIASP")) s1 ∧
    IsSEE (.Error_See "PACIASP") = true ∧
    CycleExecReady s1 ∧ Halted () s1 = .ok false s1 ∧
    (∀ fl, Form.«pacia_aarch64_instrs_integer_pac_pacia_hint».seeFloor = some fl → fl ≤ 104) ∧
    (104 : Int) < Form.«pacia_aarch64_instrs_integer_pac_pacia_hint».seeIndex := by
  intro s1
  obtain ⟨hCER1, hHalt1⟩ := seeSet_preserves_execReady s 104 hCER
  refine ⟨rfl, rfl, hCER1, hHalt1, fun fl hfl => ?_, by decide⟩
  have : fl = 104 := Option.some.inj (hfl.symm.trans rfl)
  omega

/-- `Hint.body` on `XPACLRI` (`CRm = 0#4, op2 = 7#3`) after `SEE := 104` raises `.Error_See "XPACLRI"`
and meets `xpac_hint`'s `seeFloor = some 104`. -/
theorem hint_xpaclri_see_retry (bti : Bool) (s : IsaWitness.Std.State) (hCER : CycleExecReady s) :
    let s1 : IsaWitness.Std.State := { s with regs := Register.SEE.set 104 s.regs }
    (Forms.System.Hint.body bti ⟨0#4, 7#3, by decide⟩).run s1 = .error (.User (.Error_See "XPACLRI")) s1 ∧
    IsSEE (.Error_See "XPACLRI") = true ∧
    CycleExecReady s1 ∧ Halted () s1 = .ok false s1 ∧
    (∀ fl, Form.«xpac_aarch64_instrs_integer_pac_strip_hint».seeFloor = some fl → fl ≤ 104) ∧
    (104 : Int) < Form.«xpac_aarch64_instrs_integer_pac_strip_hint».seeIndex := by
  intro s1
  obtain ⟨hCER1, hHalt1⟩ := seeSet_preserves_execReady s 104 hCER
  refine ⟨rfl, rfl, hCER1, hHalt1, fun fl hfl => ?_, by decide⟩
  have : fl = 104 := Option.some.inj (hfl.symm.trans rfl)
  omega

/-! ## Family 2: `XAFLAG` (`ImmediateComplete` `seeIndex = 703` → `xaflag`) -/

/-- `ImmediateComplete.fullBody` when `routingError x = some next` after `SEE := 703` raises
`.Error_See next` and meets `xaflag`'s `seeFloor = some 703`. -/
theorem msrImm_xaflag_see_retry (bti : Bool) (x : Forms.System.MsrImmediate.Fields) (next : String)
    (hRoute : Forms.System.MsrImmediate.routingError x = some next)
    (s : IsaWitness.Std.State) (hCER : CycleExecReady s) :
    let s1 : IsaWitness.Std.State := { s with regs := Register.SEE.set 703 s.regs }
    (Forms.System.MsrImmediate.fullBody bti x).run s1 = .error (.User (.Error_See next)) s1 ∧
    IsSEE (.Error_See next) = true ∧
    CycleExecReady s1 ∧ Halted () s1 = .ok false s1 ∧
    (∀ fl, Form.«xaflag_aarch64_instrs_integer_flags_xaflag».seeFloor = some fl → fl ≤ 703) ∧
    (703 : Int) < Form.«xaflag_aarch64_instrs_integer_flags_xaflag».seeIndex := by
  intro s1
  obtain ⟨hCER1, hHalt1⟩ := seeSet_preserves_execReady s 703 hCER
  refine ⟨?_, rfl, hCER1, hHalt1, fun fl hfl => ?_, by decide⟩
  · simp only [Forms.System.MsrImmediate.fullBody, hRoute, Prog.run_raise]
  · have : fl = 703 := Option.some.inj (hfl.symm.trans rfl)
    omega

/-! ## Family 3: `asimdimm` (`SimdScaledToFixedForms` `seeIndex = 339` → `fmov_advsimd_vector_fp16_movi`) -/

/-- `SimdScaledToFixedForms.converted` on `vector = true, hi = 0#4` after `SEE := 339` raises
`.Error_See "asimdimm"` and meets `fmov_advsimd_aarch64_instrs_vector_fp16_movi`'s `seeFloor = some 339`. -/
theorem simdScaledToFixed_asimdimm_see_retry (real : Type) [SailReal real] [SailReal.Laws real]
    (bti wide unsigned : Bool) (d n : Fin 32) (lo : BitVec 3)
    (s : IsaWitness.Std.State) (hCER : CycleExecReady s) :
    let s1 : IsaWitness.Std.State := { s with regs := Register.SEE.set 339 s.regs }
    (Forms.ScalarFP.SimdScaledToFixed.converted real bti true wide unsigned d n 0#4 lo).run s1 =
      .error (.User (.Error_See "asimdimm")) s1 ∧
    IsSEE (.Error_See "asimdimm") = true ∧
    CycleExecReady s1 ∧ Halted () s1 = .ok false s1 ∧
    (∀ fl, Form.«fmov_advsimd_aarch64_instrs_vector_fp16_movi».seeFloor = some fl → fl ≤ 339) ∧
    (339 : Int) < Form.«fmov_advsimd_aarch64_instrs_vector_fp16_movi».seeIndex := by
  intro s1
  obtain ⟨hCER1, hHalt1⟩ := seeSet_preserves_execReady s 339 hCER
  refine ⟨?_, rfl, hCER1, hHalt1, fun fl hfl => ?_, by decide⟩
  · simp only [Forms.ScalarFP.SimdScaledToFixed.converted, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, Prog.run_raise]
  · have : fl = 339 := Option.some.inj (hfl.symm.trans rfl)
    omega

/-! ## Re-decode pinning (`classifyFormAbove`) for all 3 shadowing families -/

/-- Family 1 (`PACIASP`): initial `classifyForm` picks shadowing `Hint` (`seeIndex = 104`);
re-decode `classifyFormAbove 104` pins uniquely to `pacia_hint` (ruling out `d = d0`). -/
theorem paciasp_redecode_pinned :
    let w : BitVec 32 := Forms.System.Hint.encode ⟨3#4, 1#3, by decide⟩
    classifyForm w = some Form.«hint_aarch64_instrs_system_hints» ∧
    classifyFormAbove 104 w = some Form.«pacia_aarch64_instrs_integer_pac_pacia_hint» ∧
    Form.«hint_aarch64_instrs_system_hints» ≠ Form.«pacia_aarch64_instrs_integer_pac_pacia_hint» :=
  ⟨rfl, rfl, fun h => by cases h⟩

/-- Family 1 (`XPACLRI`): initial `classifyForm` picks shadowing `Hint` (`seeIndex = 104`);
re-decode `classifyFormAbove 104` pins uniquely to `xpac_hint`. -/
theorem xpaclri_redecode_pinned :
    let w : BitVec 32 := Forms.System.Hint.encode ⟨0#4, 7#3, by decide⟩
    classifyForm w = some Form.«hint_aarch64_instrs_system_hints» ∧
    classifyFormAbove 104 w = some Form.«xpac_aarch64_instrs_integer_pac_strip_hint» ∧
    Form.«hint_aarch64_instrs_system_hints» ≠ Form.«xpac_aarch64_instrs_integer_pac_strip_hint» :=
  ⟨rfl, rfl, fun h => by cases h⟩

/-- Family 2 (`XAFLAG`): initial `classifyForm` picks shadowing `MSR (imm)` (`seeIndex = 703`);
re-decode `classifyFormAbove 703` pins uniquely to `xaflag` (ruling out `d = d0`). -/
theorem xaflag_redecode_pinned :
    classifyForm 0xD500403F#32 = some Forms.System.MsrImmediate.form ∧
    classifyFormAbove 703 0xD500403F#32 = some Form.«xaflag_aarch64_instrs_integer_flags_xaflag» ∧
    Forms.System.MsrImmediate.form ≠ Form.«xaflag_aarch64_instrs_integer_flags_xaflag» :=
  ⟨rfl, rfl, fun h => by cases h⟩

/-- Family 3 (`asimdimm` `fmov_advsimd_vector_fp16_movi`): initial `classifyForm` picks shadowing
`fcvtzs_advsimd_vector` (`seeIndex = 339`); re-decode `classifyFormAbove 339` pins uniquely to
`fmov_advsimd_vector_fp16_movi` (ruling out `d = d0`). -/
theorem asimdimm_redecode_pinned :
    classifyForm 0x0F00FC00#32 = some Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.form ∧
    classifyFormAbove 339 0x0F00FC00#32 = some Form.«fmov_advsimd_aarch64_instrs_vector_fp16_movi» ∧
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.form ≠
      Form.«fmov_advsimd_aarch64_instrs_vector_fp16_movi» :=
  ⟨rfl, rfl, fun h => by cases h⟩

/-! ## Non-vacuous witness -/

/-- Non-vacuous witness on `execInv_pilot`: `Hint.body` on `PACIASP` raises `.Error_See "PACIASP"`
with `s1.regs.SEE = 104`, `CycleExecReady s1`, `Halted () s1 = .ok false s1`, and
`classifyFormAbove (Register.SEE.get s1.regs) w` pinning uniquely to `pacia_hint ≠ hint`. -/
theorem s3_seeRetry_sat :
    ∃ sX s1 : IsaWitness.Std.State,
      let w : BitVec 32 := Forms.System.Hint.encode ⟨3#4, 1#3, by decide⟩
      s1 = { sX with regs := Register.SEE.set 104 sX.regs } ∧
      (Forms.System.Hint.body false ⟨3#4, 1#3, by decide⟩).run s1 = .error (.User (.Error_See "PACIASP")) s1 ∧
      IsSEE (.Error_See "PACIASP") = true ∧
      CycleExecReady s1 ∧ Halted () s1 = .ok false s1 ∧
      classifyForm w = some Form.«hint_aarch64_instrs_system_hints» ∧
      classifyFormAbove (Register.SEE.get s1.regs) w =
        some Form.«pacia_aarch64_instrs_integer_pac_pacia_hint» := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  obtain ⟨hRun, hSee, hCER1, hHalt1, _, _⟩ := hint_paciasp_see_retry false sX hExec.1.1
  obtain ⟨hCl0, hCl1, _⟩ := paciasp_redecode_pinned
  exact ⟨sX, { sX with regs := Register.SEE.set 104 sX.regs }, rfl, hRun, hSee, hCER1, hHalt1, hCl0,
    by simpa [Register.SEE, Regs.ref_Int, RegMap.set] using hCl1⟩


end

end IsaWitness.Std.Cycle.Proof
