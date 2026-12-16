/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchAt
public import IsaWitness.Release.Export.TwoRunFetch
public import IsaWitness.Std.Grades.Interface.Observer

/-!
# `Release.TwoRun.CycleInstrStep`: the label-changing instruction step (CT0 A4)

`instructionExecute_spair_step`: the instruction step `__InstructionExecute` from a label `S` to
a label `S'`: prefix, fetch address, fetch and the mid steps at `S`; the decode step (a per-form
`hdec`, e.g. from `CycleDecAluShift`, `CycleDecRet`, `CycleDecLdp`) from `S` to `S'`; the
retirement and the epilogue at `S'`; the error path (the exception handler) from `S` to `S'`
(`hle : S.Le S'`, e.g. `S' = S.drop ws`). Every per-location condition is a premise on the
label's own public set (not tied to `cyclePubE`), so labels with public registers fit.

`instructionExecute_spair_stepFetched`: the same with the fetch DISCHARGED by launch-1's
`sFetchPairAt_discharged_ok` (observation `eraseValue`; premises `huregs` = claim condition
`CC-TR-SYSREGEQ`, `hfetchR` = `FetchReady`, `hinvF`, `hsinvF`). `gradeEraseValue_eq`: the
Grades observer and `eraseValue` are the same function, so rules stated with either compose.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Leak (eraseValue UserContentRegsEq)
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

/-- The Grades observer is the cycle observer. -/
theorem gradeEraseValue_eq : IsaWitness.Std.Grades.gradeEraseValue = eraseValue := by
  funext e; cases e <;> rfl

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {real : Type} [SailReal real]

/-- The instruction step from `S` to `S'`: decode changes the label, the rest is at the label of
its side. -/
theorem instructionExecute_spair_step [IsaWitness.ModelIface.Step.StepFacts]
    {er : Event → Event} {S S' : SLab} (hle : S.Le S')
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- the fetch
    (hF : SFetchPairAt er S S S (fun _ => True))
    (hP : ∀ u t f, S.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- OPEN
    (hexc : SPairM er S S S' Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ()))
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S' (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    -- the decode step (per-form rules)
    (hdec : ∀ f, P f → SPairM er S S S' Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- prefix (at `S`)
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hno : ∀ l ∈ S.lab.pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    -- fetch address (at `S`)
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hfpA : ∀ l ∈ S.lab.pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
    -- mid (at `S`)
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hamb : ∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hcond : ∀ l ∈ S.lab.pub, ∀ v ∈ condFp, v.overlaps l = false)
    (hrest : ∀ l ∈ S.lab.pub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false)
    (hinvR : ∀ w r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c))
    -- handler (from `S`)
    (hu32 : ∀ s, S.sinv s → (UsingAArch32 () : SailM Bool) s = .ok false s)
    -- retirement (at `S'`)
    (hoff' : ∀ s, S'.sinv s → Debug.Off s) (huser' : ∀ s, S'.sinv s → Debug.UserCtx s)
    (hamb' : ∀ l ∈ S'.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ' : ∀ r r', S'.lab.inv r → Footprint.restore CycleAmbient r r' = r → S'.lab.inv r')
    -- end (at `S'`)
    (hready : ∀ s, S'.sinv s → StepInt.CycleEpilogueReady s)
    (hreads : ∀ l ∈ endReads, l ∈ S'.lab.pub)
    (hfpE : ∀ l ∈ S'.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false)
    (hinvE : ∀ r, S'.lab.inv r → S'.lab.inv (endCoreFn r))
    (hen : ∀ l ∈ ssReads, l ∈ S'.lab.pub)
    (hss : Loc.field .ShouldAdvanceSS ∈ S'.lab.pub)
    (hsinvE : ∀ s t : State, S'.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S'.sinv t) :
    SPairM er S S S' Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  refine instructionExecute_spairAt (S1 := S) (S2 := S) (S3 := S) (S4 := S') (S5 := S')
    (SLab.Le.refl S) (userPrefix_spair hz hno hinvP hsinvP)
    (fetchAt_spair ha64 (userFetchAddr_spair ha64 hpc hfpA hinvA hsinvA) hF hP)
    ?_ hdec (retired_spair hoff' huser' hamb' hinvQ' hpmuR)
    (fun d e => execHandler_spair d.1 d.2 e (SLab.Le.refl S) hle hu32 hexc) ?_
  · rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hamb hinvQ hpmuS hspe hcond hrest (hinvR w) hinvC
      (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hreads hfpE hinvE hen hss hsinvE

/-- `instructionExecute_spair_step` with the fetch discharged (observation `eraseValue`). -/
theorem instructionExecute_spair_stepFetched [IsaWitness.ModelIface.Step.StepFacts]
    {S S' : SLab} (hle : S.Le S')
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- the fetch (launch-1's discharge premises; `huregs` is `CC-TR-SYSREGEQ`)
    (huregs : ∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetchR : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    (hP : ∀ u t f, S.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- OPEN
    (hexc : SPairM eraseValue S S S' Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ()))
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S' (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    -- the decode step
    (hdec : ∀ f, P f → SPairM eraseValue S S S' Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- the other steps
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hno : ∀ l ∈ S.lab.pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hfpA : ∀ l ∈ S.lab.pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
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
    (hoff' : ∀ s, S'.sinv s → Debug.Off s) (huser' : ∀ s, S'.sinv s → Debug.UserCtx s)
    (hamb' : ∀ l ∈ S'.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ' : ∀ r r', S'.lab.inv r → Footprint.restore CycleAmbient r r' = r → S'.lab.inv r')
    (hready : ∀ s, S'.sinv s → StepInt.CycleEpilogueReady s)
    (hreads : ∀ l ∈ endReads, l ∈ S'.lab.pub)
    (hfpE : ∀ l ∈ S'.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false)
    (hinvE : ∀ r, S'.lab.inv r → S'.lab.inv (endCoreFn r))
    (hen : ∀ l ∈ ssReads, l ∈ S'.lab.pub)
    (hss : Loc.field .ShouldAdvanceSS ∈ S'.lab.pub)
    (hsinvE : ∀ s t : State, S'.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S'.sinv t) :
    SPairM eraseValue S S S' Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) :=
  instructionExecute_spair_step hle hPa
    (sFetchPairAt_discharged_ok hpc huregs hfetchR hinvF hsinvF) hP hexc hpmuS hpmuR hspe hdec
    hz hno hinvP hsinvP ha64 hpc hfpA hinvA hsinvA hemu hoff huser hamb hinvQ hcond hrest hinvR
    hinvC hsinvM hu32 hoff' huser' hamb' hinvQ' hready hreads hfpE hinvE hen hss hsinvE

end IsaWitness.Release.TwoRun
