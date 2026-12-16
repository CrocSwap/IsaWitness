/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchAt
public import IsaWitness.Release.Export.TwoRunFetch

/-!
# `Release.TwoRun.CycleInstrFetched`: the instruction step with the fetch discharged (C6 b3.4)

`instructionExecute_spair_fetched`: `instructionExecute_spair_fetchAt` (observation `eraseValue`)
with its OPEN fetch premise `SFetchPairAt` replaced by launch-1's discharge
`sFetchPairAt_cyclePubE_ok` (main fc2ad6892; its `hsinvF` sees the actual post-fetch
configuration, address and update, and launch-1's W11 witness `sFetchPairAt_w11_discharged`
meets its premises jointly). That discharge's premises become this theorem's:
`huregs` (both runs' registers are equal outside EL0 user content, `UserContentRegsEq`: every
system register equal across the runs), `hfetchR` (`FetchReady`: an A64 EL0 normal-return fetch on
backed public code memory, translation tables public), and the invariant preservation `hinvF` /
`hsinvF` for the fetch's writes. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Leak (eraseValue UserContentRegsEq)
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

theorem instructionExecute_spair_fetched [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {real : Type} [SailReal real]
    {S : SLab} (hS : S.lab.pub = cyclePubE)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- the fetch (launch-1's discharge premises)
    (huregs : ∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetchR : ∀ s, S.sinv s → IsaWitness.Release.TwoRun.FetchReady S.lab.pubMem s)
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
    (hexc : SPairM eraseValue S S S Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ()))
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    -- the decode step (per-form rules)
    (hdec : ∀ f, P f → SPairM eraseValue S S S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- side conditions of the other steps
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
    SPairM eraseValue S S S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) :=
  instructionExecute_spair_fetchAt hS hPa (sFetchPairAt_cyclePubE_ok hS huregs hfetchR hinvF
    hsinvF)
    hP hexc hpmuS hpmuR hspe hdec hz hinvP hsinvP ha64 hinvA hsinvA hemu hoff huser hinvQ hinvR
    hinvC hsinvM hu32 hready hinvE hsinvE

end IsaWitness.Release.TwoRun
