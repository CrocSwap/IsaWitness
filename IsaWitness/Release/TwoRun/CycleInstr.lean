/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleBody
public import IsaWitness.Release.TwoRun.CycleEndOcc
public import IsaWitness.Release.TwoRun.CyclePubEnd

/-!
# `Release.TwoRun.CycleInstr`: `__InstructionExecute` at one label (C6 b3.2)

`instructionExecute_spair_at`: `instructionExecute_spair` with every step's pairing filled in
from the step lemmas (`userPrefix_spair`, `userFetchAddr_spair`, `userMid_spair`,
`retired_spair`, `execHandler_spair`, `userEnd_spair_discharged`), all at ONE label `S` (normal
and error ends): an inductive step `SPairM er S S S Eq (__InstructionExecute ())`. It is left
with the fetch pairing (`SFetchPair`, OPEN), the decode pairing for fetched values (`hdec`, the
per-form rules' job: `decodeExecute_spair'`, `decodeBody_spair_of_form`), the exception entry
(`hexc`, OPEN), the draw-pairing premises (`QuietChoicePair`, OPEN) and the label conditions of
the step lemmas. `instructionExecute_spair_pubE`: at a label whose public set is `cyclePubE`,
the public-set conditions are discharged (`cyclePubE_joint`). Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

theorem instructionExecute_spair_at [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {er : Event → Event} {real : Type} [SailReal real] {S : SLab}
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- OPEN
    (hfetch : SFetchPair er S S S P)
    (hexc : SPairM er S S S Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ()))
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    -- the decode step (per-form rules)
    (hdec : ∀ f, P f → SPairM er S S S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- prefix
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hno : ∀ l ∈ S.lab.pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    -- fetch address
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hfpA : ∀ l ∈ S.lab.pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
    -- mid, retired, handler
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hamb : ∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hcond : ∀ l ∈ S.lab.pub, ∀ v ∈ condFp, v.overlaps l = false)
    (hrest : ∀ l ∈ S.lab.pub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false)
    (hinvR : ∀ w r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c))
    (hu32 : ∀ s, S.sinv s → (UsingAArch32 () : SailM Bool) s = .ok false s)
    -- end
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hreads : ∀ l ∈ endReads, l ∈ S.lab.pub)
    (hfpE : ∀ l ∈ S.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hen : ∀ l ∈ ssReads, l ∈ S.lab.pub)
    (hss : Loc.field .ShouldAdvanceSS ∈ S.lab.pub)
    (hsinvE : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    SPairM er S S S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  refine instructionExecute_spair (SLab.Le.refl S) (userPrefix_spair hz hno hinvP hsinvP)
    (userFetchAddr_spair ha64 hpc hfpA hinvA hsinvA) hfetch ?_ hdec
    (retired_spair hoff huser hamb hinvQ hpmuR)
    (fun d e => execHandler_spair d.1 d.2 e (SLab.Le.refl S) (SLab.Le.refl S) hu32 hexc) ?_
  · rintro ⟨enc, w⟩ hP
    obtain rfl : enc = .__A64 := hPa _ hP
    exact userMid_spair w hemu hoff huser hamb hinvQ hpmuS hspe hcond hrest (hinvR w) hinvC
      (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hreads hfpE hinvE hen hss hsinvE

theorem cyclePubE_pc : Loc.field ._PC ∈ cyclePubE := by decide

/-- `instructionExecute_spair_at` at a label whose public set is `cyclePubE`. -/
theorem instructionExecute_spair_pubE [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {er : Event → Event} {real : Type} [SailReal real] {S : SLab} (hS : S.lab.pub = cyclePubE)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    (hfetch : SFetchPair er S S S P)
    (hexc : SPairM er S S S Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ()))
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    (hdec : ∀ f, P f → SPairM er S S S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hinvR : ∀ w r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c))
    (hu32 : ∀ s, S.sinv s → (UsingAArch32 () : SailM Bool) s = .ok false s)
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hsinvE : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    SPairM er S S S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  obtain ⟨hno, hfpA, hamb, hcond, hrest, -, hfpE, hreads, hen, hss, -⟩ := cyclePubE_joint
  rw [← hS] at hno hfpA hamb hcond hrest hfpE hreads hen hss
  exact instructionExecute_spair_at hPa hfetch hexc hpmuS hpmuR hspe hdec hz hno hinvP hsinvP
    ha64 (hS ▸ cyclePubE_pc) hfpA hinvA hsinvA hemu hoff huser hamb hinvQ hcond hrest hinvR
    hinvC hsinvM hu32 hready hreads hfpE hinvE hen hss hsinvE

end IsaWitness.Release.TwoRun
