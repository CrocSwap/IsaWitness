/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserDefs
import IsaWitness.Release.Export.HostRegime
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Forms.Export.InstructionData.Api
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrame
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.S3SyncEnd
public import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
/-!
# M1a (P5): a user cycle keeps `CycleReadyKept` (Doug D1746, D306)

`cycleKeepsUser : CycleKeepsUser fullInventory @LandScopeQ357S keepLocs`, with every model fact
instantiated from the exports (`fullInventory` is the card's `s3Canon` table, as in the other
Release exports; `SEE ∉ keepLocs`).

The cycle runs from `s0 = seeReset s` to `t`; `CycleReadyKept (seeReset t)` comes from four
sources:
- after the program (`sMid`), S3's `ExecW` gives `StepReady`, `NonSecureCycle`,
  `KernelMaintainedCfg` and the synchronous-entry configuration. They carry to `t` by the end
  frame (`endAgree` / `endAgree_taken`), with `EDSCR` kept by `S3SyncEnd.pmu_edscr` and
  `userEnd`'s frame;
- at the cycle start (`s0`), `CycleReadyKept s0` gives the census, `noTx`,
  `CatchQuiet`, `CfgScope` and the emulator opcode. They carry to `t` on `keepLocs` by
  `cycle_agree`;
- `Debug.Off` is rebuilt from registers (`speOff_of_regs`, `brbeOff_of_regs`, `edscr_answers`).
  From `ExecW` at `sMid` come `Off sMid` (the EDSCR HDE/TDA/STATUS bits, via `Answers` uniqueness
  against `edscr_answers sMid`; the EDECCR value likewise), `UserCtx`, `CycleReady`,
  `NonSecureCycle` and `KernelMaintainedCfg`; the frame (`midLocs`, `EDSCR`) carries the registers
  they read to the reset state;
- the reset changes only `SEE` (`seeSet_restore`), and gives `seeClean`.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace IsaWitness.Release.Export.CycleKeepsUser
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

/-! ## Register facts -/

theorem answers_unique {α : Type} {p : SailM α} {s : State} {v v' : α}
    (h : Debug.Answers p s v) (h' : Debug.Answers p s v') : v = v' := by
  obtain ⟨u, hu, -⟩ := h s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u', hu', -⟩ := h' s ⟨rfl, rfl, rfl, rfl⟩
  rw [hu] at hu'
  cases hu'
  rfl

theorem agree_tstate {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.field .TSTATE ∈ ls) : r.TSTATE = r'.TSTATE := by
  have := congrArg (fun q : Regs => q.TSTATE) (h _ hm); simpa [Loc.copy] using this

theorem agree_nRW {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.pstate .nRW ∈ ls) : r.PSTATE.nRW = r'.PSTATE.nRW := by
  have := congrArg (fun q : Regs => q.PSTATE.nRW) (h _ hm)
  simpa [Loc.copy, PField.set, PField.get] using this

theorem seeSet_restore (k : Int) (r : Regs) :
    Footprint.restore [.bInt .SEE] r (Register.SEE.set k r) = r := by
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.SEE, Regs.ref_Int]
  have h : (r.bank_Int.set .SEE k).set .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext x; by_cases hx : x = .SEE <;> simp [RegMap.set, hx]
  rw [h]

/-- The reset keeps every location other than `SEE`. -/
theorem agree_seeReset [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {ls : List Loc} (hls : ∀ l ∈ ls, (Loc.bInt .SEE).overlaps l = false)
    (t : State) : Agree ls t.regs (seeReset t).regs :=
  agree_of_singletons fun l hl =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
      (seeSet_restore (-1) t.regs) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact hls l hl)

/-- Agreement composes through a middle state. -/
theorem agree_comp [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] {ls : List Loc}
    {a b c : Regs} (h1 : Agree ls a b) (h2 : Agree ls b c) :
    Agree ls a c :=
  agree_of_singletons fun l hl => agree_trans (fun l' hl' => by
    rw [List.mem_singleton] at hl'; subst hl'; exact h1 l' hl)
    (fun l' hl' => by rw [List.mem_singleton] at hl'; subst hl'; exact h2 l' hl)

theorem keepLocs_reach : ∀ l ∈ keepLocs, ∀ x ∈ prefixFp ++ fetchFp ++
    IsaWitness.ModelIface.Step.S3ExecChain.userMidFp, x.overlaps l = false := by
  decide +kernel

/-- The census carries over registers that agree on `keepLocs`. -/
theorem census_of_agree {r r' : Regs} (h : Agree keepLocs r r') (hc : CensusReady r) :
    CensusReady r' := by
  have eF := featureAt_of_agree h (by decide)
  have eNB := agree_bInt' h .NUM_BREAKPOINTS (by decide)
  have eNW := agree_bInt' h .NUM_WATCHPOINTS (by decide)
  have eNC := agree_bInt' h .«__num_ctx_breakpoints» (by decide)
  have eNP := agree_bInt' h .NUM_PMU_COUNTERS (by decide)
  have ePA := agree_bInt' h .«__supported_pa_size» (by decide)
  have eDZ := agree_b64' h .DCZID_EL0 (by decide)
  have eBR := agree_b64' h .BRBIDR0_EL1 (by decide)
  have eM1 := agree_b64' h .MAIR_EL1 (by decide)
  have eM2 := agree_b64' h .MAIR_EL2 (by decide)
  have eGP := agree_b64' h .GPCCR_EL3 (by decide)
  obtain ⟨d, p, pa, z, b, rm, ⟨e1, e2, e3, e4⟩⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold DebugResourcesWellFormed debugCountLimit at d ⊢
    simp only [Register.NUM_BREAKPOINTS, Register.NUM_WATCHPOINTS,
      Register.«__num_ctx_breakpoints», Regs.ref_Int, ← eNB, ← eNW, ← eNC, ← eF] at d ⊢
    exact d
  · unfold PmuCountersWellFormed at p ⊢
    simp only [Register.NUM_PMU_COUNTERS, Regs.ref_Int, ← eNP] at p ⊢; exact p
  · unfold PAMaxWellFormed at pa ⊢
    simp only [Register.«__supported_pa_size», Regs.ref_Int, ← ePA] at pa ⊢; exact pa
  · unfold ZeroBlockWellFormed at z ⊢
    simp only [Register.DCZID_EL0, Regs.ref_BitVec_64, ← eDZ, ← eF] at z ⊢; exact z
  · unfold BrbeRecordsWellFormed at b ⊢
    simp only [Register.BRBIDR0_EL1, Regs.ref_BitVec_64, ← eBR, ← eF] at b ⊢; exact b
  · unfold RmeDependencies at rm ⊢; simp only [← eF] at rm ⊢; exact rm
  · unfold Res0WalkWellFormed at e1 ⊢; simp only [← eF] at e1 ⊢; exact e1
  · exact IsaWitness.Release.Export.HostRegime.mair_congr e2 (agree_features' h (by decide)).symm
      (agree_b64' h .SCR_EL3 (by decide)).symm (agree_b64' h .HCR_EL2 (by decide)).symm
      (agree_b32' h .SCR (by decide)).symm eM1.symm eM2.symm
  · unfold GptConfigWellFormed at e3 ⊢
    simp only [Register.GPCCR_EL3, Regs.ref_BitVec_64, ← eGP, ← eF] at e3 ⊢; exact e3
  · unfold RealmEL2 at e4 ⊢; simp only [← eF] at e4 ⊢; exact e4

theorem secEnc_of_agree {r r' : Regs} (h : Agree midLocs r r') (hc : SecurityEncodingValid r) :
    SecurityEncodingValid r' := by
  have eF := featureAt_of_agree h (by decide)
  have eS := agree_b64' h .SCR_EL3 (by decide)
  unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at hc ⊢
  simp only [Register.SCR_EL3, Regs.ref_BitVec_64, ← eS, ← eF] at hc ⊢
  exact hc

theorem nonSecure_of_agree {r r' : Regs} (h : Agree midLocs r r') (hc : NonSecureCycle r) :
    NonSecureCycle r' := by
  have eF := featureAt_of_agree h (by decide)
  have eS := agree_b64' h .SCR_EL3 (by decide)
  obtain ⟨a, b, c⟩ := hc
  refine ⟨(eF _).symm.trans a, ?_, ?_⟩
  · simpa only [haveEL, eF] using b
  · simpa only [Register.SCR_EL3, Regs.ref_BitVec_64, eS] using c

/-- The kernel-maintained configuration carries over agreement on `midLocs` and `EDSCR` (the MAIR
encodings come from the census side). -/
theorem kmc_of_agree {r r' : Regs} (h : Agree midLocs r r')
    (hE : r.bank_BitVec_32 ._EDSCR = r'.bank_BitVec_32 ._EDSCR) (hc : KernelMaintainedCfg r)
    (hmair : MairEncodingsWellFormed r') : KernelMaintainedCfg r' := by
  have h' : Agree (.bBitVec_32 ._EDSCR :: midLocs) r r' := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · show Loc.copy (.bBitVec_32 ._EDSCR) r r' = r'
      simp only [Loc.copy]
      rw [hE]
      have e : RegMap.set r'.bank_BitVec_32 ._EDSCR (r'.bank_BitVec_32 ._EDSCR) =
          r'.bank_BitVec_32 := by
        funext k; by_cases hk : k = ._EDSCR <;> simp [RegMap.set, hk]
      rw [e]
    · exact h l hl
  have eF := featureAt_of_agree h (by decide)
  obtain ⟨atoms, ed, -, e0⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Ctx.holds_of_agree h' _ (fun a ha => ?_) atoms
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨_, rfl, by decide⟩
  · rcases ed with ed | ed
    · exact .inl ((Atom.holds_of_agree h' _ rfl (by decide)).symm.trans ed)
    · exact .inr ((Atom.holds_of_agree h' _ rfl (by decide)).symm.trans ed)
  · exact hmair
  · have e1 := agree_b64' h .SCR_EL3 (by decide)
    have e2 := agree_b64' h .HCR_EL2 (by decide)
    have e3 := agree_b64' h .TCR_EL1 (by decide)
    have e4 := agree_b64' h .TCR_EL2 (by decide)
    have e5 := agree_b32' h .SCR (by decide)
    have e6 := agree_features' h (by decide)
    unfold EL0E0pd1 at e0 ⊢
    rwa [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]

/-! ## The cycle -/

section Main
variable [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]

variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.StepFacts]

end Main

end IsaWitness.Release.Export.CycleKeepsUser
