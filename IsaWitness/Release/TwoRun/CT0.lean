/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleTopNS
public import IsaWitness.Release.TwoRun.CycleInstrStep

/-!
# `Release.TwoRun.CT0`: CT0's final statement and its chain, open pieces as hypotheses

**The statement** (`CT0Claim real inv er S`): from any two states related on public data
(`SLow S s s'`: the label's public registers and memory agree, its choice/occurrence counters
agree (`Low.choice`: claim condition `CC-TR-UNKNOWN`, `Std.TwoRun.OraclePublic`), and both
states are in the deployment scope `S.sinv`), if the first run takes `n` user steps
(`RunG (UserCycle real inv) n s t`: SEE reset, then one complete `.instr` cycle at EL0), then
the second run takes `n` user steps to some `t'`, the two runs' observations agree under the
observer `er` (`SameObs er s t s' t'`: the events each run appends are equal after `er`), and
the end states are again related (`SLow S t t'`).

The deployment scope sits in `S.sinv` (to align with TrustV: after the seal, in the card window,
no SPE/BRBE profiling session; here: `Debug.Off` (no self-hosted debug, PMU/SPE quiet),
`Debug.UserCtx` (EL0 AArch64), `FEAT_TME` off, `BttNotReset`, no FEAT_NMI, no interrupt pending
`QuietPend` (claim condition `CC-TR-IRQPUBLIC`)). The public set is the label's
(`CyclePubOK` gives the cycle's required public locations for `cyclePubE`).

**The chain** (`ct0_chain`): `runG` over `stepPair_userCycle` (SEE reset) over
`stepPair_instrCycle` over `topLevel_spair_ns` (draws, interrupt poll by `hpoll_of_quiet`, its
choices by `tpiChoicePair_discharged`, reset check, no SError, instruction step). Every OPEN
piece is a named hypothesis:
* `hlock` — **B4-LOCK** (reviewer-2 MED-1): related states step together;
* `hsee` — **B4**: the SEE reset keeps `SLow` (from `S` to the post-reset label `S₀`);
* `hns` — **B4**: no SError on the interrupt-caught block (`userBody_noSError_*`);
* `hbody` — **B3** (+ **M3**, **B5**): the instruction step pairs from `S₀` to `S`; discharged by
  `instructionExecute_spair_stepFetched` (fetch: `CC-TR-SYSREGEQ` `huregs`, `CC-TR-CODEPUB`
  `FetchReady`) with per-class decode rules `hdec` over the
  program's words (`CycleDecAddSubImm`, `CycleDecAluShift`, `CycleDecLdp`, `CycleDecRet`, whose
  `ProfilePair` is **M3**); `ct0_chain_fetched` states it with that instantiation.
Nothing here is the CT0 claim until every hypothesis above is discharged and signed off.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (pollLocs)
open IsaWitness.Std.Translate
open IsaWitness.Std.Leak (eraseValue UserContentRegsEq)
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

/-- **CT0's statement**: related states give `n`-step user runs with equal observations and
related ends. -/
def CT0Claim (real : Type) [SailReal real] (inv : InventoryWitnesses) (er : Event → Event)
    (S : SLab) : Prop :=
  ∀ (n : Nat) (s s' t : State), SLow S s s' → RunG (UserCycle real inv) n s t →
    ∃ t', RunG (UserCycle real inv) n s' t' ∧ SameObs er s t s' t' ∧ SLow S t t'

/-- B4-LOCK, the lockstep obligation (reviewer-2 MED-1): from related states, if the first run
takes a user step then so does the second. -/
def Lockstep (real : Type) [SailReal real] (inv : InventoryWitnesses) (S : SLab) : Prop :=
  ∀ s s' t, SLow S s s' → UserCycle real inv s t → ∃ t', UserCycle real inv s' t'

/-- CT0 from lockstep and a one-step pairing at a constant label. -/
theorem ct0_of_stepPair {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S : SLab} (hlock : Lockstep real inv S)
    (hst : StepPair er (UserCycle real inv) S S) : CT0Claim real inv er S := by
  intro n s s' t hs hr
  induction hr generalizing s' with
  | zero s => exact ⟨s', RunG.zero s', SameObs.nil rfl rfl, hs⟩
  | succ hstep _ ih =>
    rename_i u
    obtain ⟨u', hu'⟩ := hlock _ _ _ hs hstep
    obtain ⟨ho, hl⟩ := hst _ _ _ _ hs hstep hu'
    obtain ⟨t', hr', ho', hl'⟩ := ih u' hl
    exact ⟨t', RunG.succ hu' hr', ho.trans ho', hl'⟩

/-- **CT0 chain**, every open piece a named hypothesis (see the module doc). -/
theorem ct0_chain [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {S S₀ : SLab} (hle : S₀.Le S)
    -- deployment scope at the post-reset label
    (hoff : ∀ s, S₀.sinv s → Debug.Off s)
    (hq : ∀ s, S₀.sinv s → Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ s, S₀.sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ s, S₀.sinv s → BttNotReset s.regs)
    -- the label (poll's read set public; the scope ignores the poll's choice updates)
    (hagreeP : ∀ s s' : State, SLow S₀ s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ s t : State, S₀.sinv s → t.regs = s.regs → t.mem = s.mem → S₀.sinv t)
    -- OPEN B4-LOCK
    (hlock : Lockstep real inv S)
    -- OPEN B4: SEE reset
    (hsee : ∀ s s', SLow S s s' → SLow S₀ (seeReset s) (seeReset s'))
    -- OPEN B4: no SError
    (hns : ∀ s, S₀.sinv s → ∀ (i : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) s ≠
        .error (.User (.Error_SError i)) r)
    -- OPEN B3 (+ M3 in RET's decode rule, B5)
    (hbody : SPairM er S₀ S₀ S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT0Claim real inv er S := by
  have huser : ∀ s, S₀.sinv s → Debug.UserCtx s := fun s h => (hq s h).1
  have htop := topLevel_spair_ns (er := er) hle hoff huser htme (hpoll_of_quiet hq)
    (fun _ => tpiChoicePair_discharged huser htme hagreeP hsinvT) hbtt hbody hns
  exact ct0_of_stepPair hlock (stepPair_userCycle hsee (stepPair_instrCycle htop))

/-- **CT0 chain, instruction step instantiated** (`instructionExecute_spair_stepFetched`; the
INST_SPEC PMU and SPE pre-execution choices discharged under `Debug.Off`), observer `eraseValue`.
-/
theorem ct0_chain_fetched [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {S S₀ : SLab} (hle : S₀.Le S)
    -- deployment scope at the post-reset label
    (hoff : ∀ s, S₀.sinv s → Debug.Off s)
    (hq : ∀ s, S₀.sinv s → Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ s, S₀.sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ s, S₀.sinv s → BttNotReset s.regs)
    -- the label: poll and mid read sets agree; the scope ignores choice and ambient updates
    (hagreeP : ∀ s s' : State, SLow S₀ s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ s t : State, S₀.sinv s → t.regs = s.regs → t.mem = s.mem → S₀.sinv t)
    (hagreeM : ∀ s s' : State, SLow S₀ s s' → Agree midLocs s.regs s'.regs)
    (hsinvAmb : ∀ s t : State, S₀.sinv s → t.mem = s.mem →
      Footprint.restore CycleAmbient s.regs t.regs = s.regs → S₀.sinv t)
    -- OPEN B4-LOCK
    (hlock : Lockstep real inv S)
    -- OPEN B4: SEE reset
    (hsee : ∀ s s', SLow S s s' → SLow S₀ (seeReset s) (seeReset s'))
    -- OPEN B4: no SError
    (hns : ∀ s, S₀.sinv s → ∀ (i : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) s ≠
        .error (.User (.Error_SError i)) r)
    -- the instruction step (`instructionExecute_spair_stepFetched`'s premises at `S₀ → S`)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- the fetch (launch-1's discharge premises; `huregs` is `CC-TR-SYSREGEQ`)
    (huregs : ∀ s₁ s₂, SLow S₀ s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetchR : ∀ s, S₀.sinv s → FetchReady S₀.lab.pubMem s)
    (hinvF : ∀ r gp, S₀.lab.inv r → S₀.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S₀.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S₀.sinv t)
    (hP : ∀ u t f, S₀.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- OPEN (instruction step: undefined-fault entry; INST_RETIRED PMU choice at `S`)
    (hexc : SPairM eraseValue S₀ S₀ S Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ()))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    -- OPEN B3 (+ M3: RET's `ProfilePair`): per-class decode rules over the program's words
    (hdec : ∀ f, P f → SPairM eraseValue S₀ S₀ S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- the other steps
    (hz : ∀ s, S₀.sinv s → EdesrZero s.regs)
    (hno : ∀ l ∈ S₀.lab.pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false)
    (hinvP : ∀ r, S₀.lab.inv r → S₀.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S₀.sinv s → S₀.sinv (setReg pipeReg () s))
    (ha64 : ∀ s, S₀.sinv s → s.regs.PSTATE.nRW = 0#1) (hpc : Loc.field ._PC ∈ S₀.lab.pub)
    (hfpA : ∀ l ∈ S₀.lab.pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false)
    (hinvA : ∀ r, S₀.lab.inv r → S₀.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S₀.sinv s → S₀.sinv { s with regs := fetchAddrSet s.regs })
    (hemu : ∀ s, S₀.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hamb : ∀ l ∈ S₀.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ : ∀ r r', S₀.lab.inv r → Footprint.restore CycleAmbient r r' = r → S₀.lab.inv r')
    (hcond : ∀ l ∈ S₀.lab.pub, ∀ v ∈ condFp, v.overlaps l = false)
    (hrest : ∀ l ∈ S₀.lab.pub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false)
    (hinvR : ∀ w r, S₀.lab.inv r → S₀.lab.inv (midRest w r))
    (hinvC : ∀ r c, S₀.lab.inv r → S₀.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S₀.sinv u → S₀.sinv (midState w u c))
    (hu32 : ∀ s, S₀.sinv s → (UsingAArch32 () : SailM Bool) s = .ok false s)
    (hoff' : ∀ s, S.sinv s → Debug.Off s) (huser' : ∀ s, S.sinv s → Debug.UserCtx s)
    (hamb' : ∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ' : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hreads : ∀ l ∈ endReads, l ∈ S.lab.pub)
    (hfpE : ∀ l ∈ S.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hen : ∀ l ∈ ssReads, l ∈ S.lab.pub)
    (hss : Loc.field .ShouldAdvanceSS ∈ S.lab.pub)
    (hsinvE : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    CT0Claim real inv eraseValue S := by
  have huser : ∀ s, S₀.sinv s → Debug.UserCtx s := fun s h => (hq s h).1
  exact ct0_chain hle hoff hq htme hbtt hagreeP hsinvT hlock hsee hns
    (instructionExecute_spair_stepFetched hle hPa huregs hfetchR hinvF hsinvF hP hexc
      (pmuInstSpec_quietChoicePair_discharged hoff huser hagreeM hsinvAmb) hpmuR
      (spePre_quietChoicePair_discharged hoff hagreeM hsinvAmb) hdec
      hz hno hinvP hsinvP ha64 hpc hfpA hinvA hsinvA hemu hoff huser hamb hinvQ hcond hrest hinvR
      hinvC hsinvM hu32 hoff' huser' hamb' hinvQ' hready hreads hfpE hinvE hen hss hsinvE)

end IsaWitness.Release.TwoRun
