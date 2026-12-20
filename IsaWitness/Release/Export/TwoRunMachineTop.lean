/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunPairRetry
public import IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
public import IsaWitness.Release.Export.BtypeNextCycle
public import IsaWitness.Release.Export.FormsStepDataProcImm
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepLoadStorePair
public import IsaWitness.Release.TwoRun.StoreDecode
public import IsaWitness.Cycle.Export.MachinePrimitives

/-!
# D2713 E-IW Part 2: Full `machineTop` Dichotomy, LDP/STP/Scalar & Generic ALU/Branch Supply

Public Release export (zero program-specific constants, no fixed handoff EL):
1. **Full `machineTop` (`__TopLevel`) exhaustive 4-way split** (`machineTop_four_way`) under
   `Debug.Off s`:
   - `AsyncInterruptOutcome`: async interrupt returned (`TopInterrupted`) or raised by
     `TakePendingInterrupts` and caught by `topHandler` before `resetCheck; userBody` runs;
   - `FetchStageFault`: no pending interrupt; fault in `resetCheck; userPrefix` (to `topHandler`)
     or in `userFetchAddr; __FetchInstr; userMid` (caught by `execHandler; userEnd` or `topHandler`);
   - `DecodeExecFault`: fetch and `userMid` succeeded with `(enc, word)`, and `__DecodeExecute`
     (or `PMUEvent`/`userEnd`) raised an exception caught by `execHandler; userEnd` or `topHandler`;
   - `NormalInstrCommit`: full fetch → `userMid` → `__DecodeExecute = .ok () x` →
     `PMUEvent PMU_EVENT_INST_RETIRED` → `userEnd = .ok () t` (with `BTypeNext t = 0`).
2. **Forward `machineTop` lifters**: `machineTop_of_decodeA64_ok`,
   `machineTop_of_decodeA64_exceptionTaken`, `machineTop_of_fetch_exceptionTaken`,
   `machineTop_of_async_exceptionTaken`.
3. **`LdpOffset` (64-bit GPR pair, including high-half fault) + `StpPre`/`StpOffset` +
   scalar `Mem_read__2`/`Mem_set__2`**, lifted through `machineTop` with full
   `AbortUserProjection` (`EL ∈ {EL1, EL2}`, `ELR`, `SPSR`, all 31 GPRs, unchanged `SP_EL0`,
   `TPIDR_EL0`/`TPIDRRO_EL0`, `FPCR`/`FPSR`, low 128-bit `V`, and exact physical memory/tag frame).
4. **Generic pure-form (ALU & direct branch) `PureNoMem`** commit & zero-memory-mutation theorems
   over ANY `FormData.Step`, lifted to `machineTop`.
-/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.BtypeNextCycle
open IsaWitness.Release.Export.TwoRunPairRetry
open IsaWitness.Release.TwoRun.Store
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Release.Export.TwoRunMachineTop
set_option autoImplicit false

export IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
  (memRead2_scalar_dichotomy memRead2_pairQuantity_dichotomy
   memSet2_scalar_dichotomy memSet2_pairQuantity_dichotomy
   SavedUserSpsr AbortUserProjection AbortUserProjectionReady
   dataAbort_entry_projection abortUserProjection_through_userEnd)

export IsaWitness.Release.Export.BtypeNextCycle
  (topLevel_cases NormalEnd TopInterrupted TopCaught normalEnd_btypeNext)

/-! ## 1. Full `machineTop` (`__TopLevel`) exhaustive 4-way split & forward lifters -/

private theorem bind_ok' {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (m >>= k) s = .ok b t) : ∃ a u, m s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind m k s = _ at h
  unfold EStateM.bind at h
  cases hm : m s with
  | ok a u => rw [hm] at h; exact ⟨a, u, rfl, h⟩
  | error e u => rw [hm] at h; cases h

private theorem bind_err' {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State}
    {e : Error exception} (h : (m >>= k) s = .error e t) :
    m s = .error e t ∨ ∃ a u, m s = .ok a u ∧ k a u = .error e t := by
  change EStateM.bind m k s = _ at h
  unfold EStateM.bind at h
  cases hm : m s with
  | ok a u => rw [hm] at h; exact Or.inr ⟨a, u, rfl, h⟩
  | error e' u => rw [hm] at h; injection h with he hu; subst he; subst hu; exact Or.inl rfl

/-- Fetch + `userMid` prefix inside `userBody`'s `sailTryCatch`. -/
@[expose] def userFetchToMid : SailM (__InstrEnc × BitVec 32) := do
  let pc ← userFetchAddr
  let fetched ← __FetchInstr pc
  userMid fetched.1 fetched.2
  pure fetched

/-- Async interrupt outcome: `TakePendingInterrupts` either returned `true` (`TopInterrupted`)
or raised an exception caught by `topHandler` before `resetCheck; userBody` ran. -/
@[expose] def AsyncInterruptOutcome (s t : State) : Prop :=
  TopInterrupted s t ∨
  ∃ (req : InterruptReq) (s0 u : State) (e : exception),
    cycleDraws s = .ok req s0 ∧
    TakePendingInterrupts req s0 = .error (.User e) u ∧
    topHandler e u = .ok () t

/-- Fetch/pre-decode fault outcome: no pending interrupt; `resetCheck; userPrefix` raised to
`topHandler`, OR `resetCheck; userPrefix` succeeded and `userFetchToMid` raised `.User e`
(caught by `execHandler` + `userEnd`, or propagating to `topHandler`). -/
@[expose] def FetchStageFault (s t : State) : Prop :=
  ∃ (req : InterruptReq) (s0 s1 : State),
    cycleDraws s = .ok req s0 ∧
    TakePendingInterrupts req s0 = .ok false s1 ∧
    ((∃ e u, (do resetCheck; userPrefix : SailM (__InstrEnc × BitVec 32)) s1 = .error (.User e) u ∧
        topHandler e u = .ok () t) ∨
     (∃ s2 drawn s3 e u,
        resetCheck s1 = .ok () s2 ∧ userPrefix s2 = .ok drawn s3 ∧
        userFetchToMid s3 = .error (.User e) u ∧
        ((∃ h, execHandler drawn.1 drawn.2 e u = .ok () h ∧ userEnd h = .ok () t) ∨
         (∃ e' v, (do let _ ← execHandler drawn.1 drawn.2 e; userEnd : SailM Unit) u =
           .error (.User e') v ∧ topHandler e' v = .ok () t))))

/-- `__DecodeExecute` (or post-exec `PMUEvent`/`userEnd`) exception outcome: fetch and `userMid`
succeeded with `(enc, word)` at state `m`, and `__DecodeExecute enc word` (or `PMUEvent`/`userEnd`)
raised `.User e`, handled by `execHandler` + `userEnd` or `topHandler`. -/
@[expose] def DecodeExecFault (real : Type) [SailReal real] (s t : State) : Prop :=
  ∃ (req : InterruptReq) (s0 s1 s2 s3 : State) (drawn : __InstrEnc × BitVec 32)
    (pc : BitVec 64) (s4 s5 m : State) (fetched : __InstrEnc × BitVec 32),
    cycleDraws s = .ok req s0 ∧
    TakePendingInterrupts req s0 = .ok false s1 ∧
    resetCheck s1 = .ok () s2 ∧
    userPrefix s2 = .ok drawn s3 ∧
    userFetchAddr s3 = .ok pc s4 ∧
    __FetchInstr pc s4 = .ok fetched s5 ∧
    userMid fetched.1 fetched.2 s5 = .ok () m ∧
    ((∃ e u,
        ((__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit) >>= fun _ => PMUEvent PMU_EVENT_INST_RETIRED) m = .error (.User e) u ∧
        ((∃ h, execHandler drawn.1 drawn.2 e u = .ok () h ∧ userEnd h = .ok () t) ∨
         (∃ e' v, (do let _ ← execHandler drawn.1 drawn.2 e; userEnd : SailM Unit) u =
           .error (.User e') v ∧ topHandler e' v = .ok () t))) ∨
     (∃ x r e' v,
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit) m = .ok () x ∧
        PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧
        userEnd r = .error (.User e') v ∧ topHandler e' v = .ok () t))

/-- Normal instruction commit through the complete `machineTop` pipeline, with `BTypeNext = 0`. -/
@[expose] def NormalInstrCommit (real : Type) [SailReal real] (s t : State) : Prop :=
  ∃ (req : InterruptReq) (s0 s1 s2 s3 : State) (drawn : __InstrEnc × BitVec 32)
    (pc : BitVec 64) (s4 s5 m x r : State) (fetched : __InstrEnc × BitVec 32),
    cycleDraws s = .ok req s0 ∧
    TakePendingInterrupts req s0 = .ok false s1 ∧
    resetCheck s1 = .ok () s2 ∧
    userPrefix s2 = .ok drawn s3 ∧
    userFetchAddr s3 = .ok pc s4 ∧
    __FetchInstr pc s4 = .ok fetched s5 ∧
    userMid fetched.1 fetched.2 s5 = .ok () m ∧
    (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit) m = .ok () x ∧
    PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧
    userEnd r = .ok () t ∧
    Register.BTypeNext.get t.regs = 0#2

private theorem inner_of_fetchToMid_err (real : Type) [SailReal real] {s3 v : State}
    {err : Error exception} (h : userFetchToMid s3 = .error err v) :
    (do
      let pc ← userFetchAddr
      let fetched ← __FetchInstr pc
      userMid fetched.1 fetched.2
      (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
      PMUEvent PMU_EVENT_INST_RETIRED) s3 = .error err v := by
  unfold userFetchToMid at h
  rcases bind_err' h with h1 | ⟨pc, s4, h1, h2⟩
  · simp only [bind, EStateM.bind, h1]
  · rcases bind_err' h2 with h2e | ⟨f, s5, h2ok, h3⟩
    · simp only [bind, EStateM.bind, h1, h2e]
    · rcases bind_err' h3 with h3e | ⟨_, m, h3ok, h4⟩
      · simp only [bind, EStateM.bind, h1, h2ok, h3e]
      · simp only [pure, EStateM.pure] at h4; cases h4

/-- **Exhaustive 4-way split of `machineTop real s = .ok () t`** under `Debug.Off s`:
every returning top-level cycle is either an async interrupt, a fetch/pre-decode fault, a
decode/execute fault, or a normal committed instruction (with `BTypeNext = 0`). -/
theorem machineTop_four_way [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {real : Type} [SailReal real] {s t : State} (hoff : Debug.Off s)
    (h : machineTop real s = .ok () t) :
    AsyncInterruptOutcome s t ∨ FetchStageFault s t ∨ DecodeExecFault real s t ∨
      NormalInstrCommit real s t := by
  rcases topLevel_cases hoff h with hnorm | hint | hcaught
  · obtain ⟨req, s0, s1, hdraws, htpi, hrest⟩ := hnorm
    obtain ⟨_, s2, hreset, hbody⟩ := bind_ok' hrest
    unfold userBody at hbody
    obtain ⟨drawn, s3, hpre, htry_end⟩ := bind_ok' hbody
    obtain ⟨_, hmid_out, htry, hend⟩ := bind_ok' htry_end
    unfold sailTryCatch PreSail.sailTryCatch EStateM.tryCatch at htry
    cases hinner : (do
        let pc ← userFetchAddr
        let fetched ← __FetchInstr pc
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        PMUEvent PMU_EVENT_INST_RETIRED) s3 with
    | ok u v =>
      rw [hinner] at htry
      injection htry with _ hv; subst hv
      obtain ⟨pc, s4, haddr, h1⟩ := bind_ok' hinner
      obtain ⟨fetched, s5, hfetch, h2⟩ := bind_ok' h1
      obtain ⟨_, m, hmid, h3⟩ := bind_ok' h2
      obtain ⟨_, x, hdec, hpmu⟩ := bind_ok' h3
      exact Or.inr (Or.inr (Or.inr ⟨req, s0, s1, s2, s3, drawn, pc, s4, s5, m, x, v, fetched,
        hdraws, htpi, hreset, hpre, haddr, hfetch, hmid, hdec, hpmu, hend,
        userEnd_ok_btypeNext hend⟩))
    | error err v =>
      rw [hinner] at htry
      cases err with
      | User e =>
        cases hpre3 : userFetchToMid s3 with
        | error err3 v3 =>
          have hmatch := inner_of_fetchToMid_err real hpre3
          rw [hinner] at hmatch
          injection hmatch with he hv; subst he; subst hv
          exact Or.inr (Or.inl ⟨req, s0, s1, hdraws, htpi, Or.inr ⟨s2, drawn, s3, e, v,
            hreset, hpre, hpre3, Or.inl ⟨hmid_out, htry, hend⟩⟩⟩)
        | ok fetched m =>
          unfold userFetchToMid at hpre3
          obtain ⟨pc, s4, haddr_ok, h1⟩ := bind_ok' hpre3
          obtain ⟨f2, s5, hf_ok, h2⟩ := bind_ok' h1
          obtain ⟨_, m2, hmid_ok, hpure⟩ := bind_ok' h2
          simp only [pure, EStateM.pure] at hpure
          injection hpure with hfEq hmEq; subst hfEq; subst hmEq
          have hdec_e : ((__DecodeExecute (real := real) f2.1 f2.2 : SailM Unit) >>= fun _ => PMUEvent PMU_EVENT_INST_RETIRED) m2 = .error (.User e) v := by
            simp only [bind, EStateM.bind, haddr_ok, hf_ok, hmid_ok] at hinner
            exact hinner
          exact Or.inr (Or.inr (Or.inl ⟨req, s0, s1, s2, s3, drawn, pc, s4, s5, m2, f2,
            hdraws, htpi, hreset, hpre, haddr_ok, hf_ok, hmid_ok,
            Or.inl ⟨e, v, hdec_e, Or.inl ⟨hmid_out, htry, hend⟩⟩⟩))
      | _ => simp only [EStateM.throw] at htry; cases htry
  · exact Or.inl (Or.inl hint)
  · obtain ⟨req, s0, e, u, hdraws, hblock, htop⟩ := hcaught
    unfold topBlock at hblock
    rcases bind_err' hblock with htpi_e | ⟨taken, s1, htpi_ok, hite⟩
    · exact Or.inl (Or.inr ⟨req, s0, u, e, hdraws, htpi_e, htop⟩)
    · cases taken with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] at hite; cases hite
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hite
        rcases bind_err' hite with hreset_e | ⟨_, s2, hreset_ok, hbody_e⟩
        · exact Or.inr (Or.inl ⟨req, s0, s1, hdraws, htpi_ok,
            Or.inl ⟨e, u, by simp only [bind, EStateM.bind, hreset_e], htop⟩⟩)
        · unfold userBody at hbody_e
          rcases bind_err' hbody_e with hpre_e | ⟨drawn, s3, hpre_ok, htry_e⟩
          · exact Or.inr (Or.inl ⟨req, s0, s1, hdraws, htpi_ok,
              Or.inl ⟨e, u, by simp only [bind, EStateM.bind, hreset_ok, hpre_e], htop⟩⟩)
          · cases hpre3 : userFetchToMid s3 with
            | error err3 v3 =>
              have hinner_e := inner_of_fetchToMid_err real hpre3
              cases err3 with
              | User e3 =>
                have hhe : (do let _ ← execHandler drawn.1 drawn.2 e3; userEnd : SailM Unit) v3 =
                    .error (.User e) u := by
                  change EStateM.bind (EStateM.tryCatch _ _) _ s3 = _ at htry_e
                  unfold EStateM.bind EStateM.tryCatch at htry_e
                  rw [hinner_e] at htry_e
                  exact htry_e
                exact Or.inr (Or.inl ⟨req, s0, s1, hdraws, htpi_ok,
                  Or.inr ⟨s2, drawn, s3, e3, v3, hreset_ok, hpre_ok, hpre3,
                    Or.inr ⟨e, u, hhe, htop⟩⟩⟩)
              | _ =>
                change EStateM.bind (EStateM.tryCatch _ _) _ s3 = _ at htry_e
                unfold EStateM.bind EStateM.tryCatch at htry_e
                rw [hinner_e] at htry_e
                simp only [EStateM.throw] at htry_e
                cases htry_e
            | ok fetched m =>
              unfold userFetchToMid at hpre3
              obtain ⟨pc, s4, haddr_ok, h1⟩ := bind_ok' hpre3
              obtain ⟨f2, s5, hf_ok, h2⟩ := bind_ok' h1
              obtain ⟨_, m2, hmid_ok, hpure⟩ := bind_ok' h2
              simp only [pure, EStateM.pure] at hpure
              injection hpure with hfEq hmEq; subst hfEq; subst hmEq
              cases hdec_r : ((__DecodeExecute (real := real) f2.1 f2.2 : SailM Unit) >>= fun _ => PMUEvent PMU_EVENT_INST_RETIRED) m2 with
              | error errD vD =>
                have hinner_e : (do
                    let pc ← userFetchAddr
                    let fetched ← __FetchInstr pc
                    userMid fetched.1 fetched.2
                    (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
                    PMUEvent PMU_EVENT_INST_RETIRED) s3 = .error errD vD := by
                  simp only [bind, EStateM.bind, haddr_ok, hf_ok, hmid_ok]
                  exact hdec_r
                cases errD with
                | User eD =>
                  have hhe : (do let _ ← execHandler drawn.1 drawn.2 eD; userEnd : SailM Unit) vD =
                      .error (.User e) u := by
                    change EStateM.bind (EStateM.tryCatch _ _) _ s3 = _ at htry_e
                    unfold EStateM.bind EStateM.tryCatch at htry_e
                    rw [hinner_e] at htry_e
                    exact htry_e
                  exact Or.inr (Or.inr (Or.inl ⟨req, s0, s1, s2, s3, drawn, pc, s4, s5, m2, f2,
                    hdraws, htpi_ok, hreset_ok, hpre_ok, haddr_ok, hf_ok, hmid_ok,
                    Or.inl ⟨eD, vD, hdec_r, Or.inr ⟨e, u, hhe, htop⟩⟩⟩))
                | _ =>
                  change EStateM.bind (EStateM.tryCatch _ _) _ s3 = _ at htry_e
                  unfold EStateM.bind EStateM.tryCatch at htry_e
                  rw [hinner_e] at htry_e
                  simp only [EStateM.throw] at htry_e
                  cases htry_e
              | ok _ r =>
                have hinner_ok : (do
                    let pc ← userFetchAddr
                    let fetched ← __FetchInstr pc
                    userMid fetched.1 fetched.2
                    (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
                    PMUEvent PMU_EVENT_INST_RETIRED) s3 = .ok () r := by
                  simp only [bind, EStateM.bind, haddr_ok, hf_ok, hmid_ok]
                  exact hdec_r
                obtain ⟨_, x, hdec_ok, hpmu_ok⟩ := bind_ok' hdec_r
                have hend_e : userEnd r = .error (.User e) u := by
                  change EStateM.bind (EStateM.tryCatch _ _) _ s3 = _ at htry_e
                  unfold EStateM.bind EStateM.tryCatch at htry_e
                  rw [hinner_ok] at htry_e
                  exact htry_e
                exact Or.inr (Or.inr (Or.inl ⟨req, s0, s1, s2, s3, drawn, pc, s4, s5, m2, f2,
                  hdraws, htpi_ok, hreset_ok, hpre_ok, haddr_ok, hf_ok, hmid_ok,
                  Or.inr ⟨x, r, e, u, hdec_ok, hpmu_ok, hend_e, htop⟩⟩))

/-- Forward lifter: normal `__DecodeA64` commit → `machineTop real s = .ok () t`. -/
theorem machineTop_of_decodeA64_ok [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {real : Type} [SailReal real] {s s0 s1 s2 s3 s4 s5 m x r t : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc : BitVec 64} {word : BitVec 32}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, word) s5)
    (hmid : userMid .__A64 word s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (hdec : (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m = .ok () x)
    (hpmu : PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r)
    (hend : userEnd r = .ok () t) :
    machineTop real s = .ok () t := by
  have hde : (__DecodeExecute (real := real) .__A64 word : SailM Unit) m = .ok () x := by
    rw [decodeExecute_eq word m hnoHalt (fun _ _ h => by rw [hdec] at h; cases h), hdec]
  unfold machineTop
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s hoff]
  simp only [bind, EStateM.bind, hdraws, interruptCatch, sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, htpi, Bool.not_false, ↓reduceIte, hreset, userBody, hpre, haddr, hfetch,
    hmid, hde, hpmu, hend]

/-- Forward lifter: synchronous `__DecodeA64` `Error_ExceptionTaken ()` (e.g. data abort) caught
by `execHandler` + `userEnd` → `machineTop real s = .ok () t`. -/
theorem machineTop_of_decodeA64_exceptionTaken
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {real : Type} [SailReal real] {s s0 s1 s2 s3 s4 s5 m tE t : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc : BitVec 64} {word : BitVec 32}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, word) s5)
    (hmid : userMid .__A64 word s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (hdec : (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m =
      .error (.User (.Error_ExceptionTaken ())) tE)
    (hend : userEnd tE = .ok () t) :
    machineTop real s = .ok () t := by
  have hde : (__DecodeExecute (real := real) .__A64 word : SailM Unit) m =
      .error (.User (.Error_ExceptionTaken ())) tE := by
    rw [decodeExecute_eq word m hnoHalt (fun e _ h => by
      rw [hdec] at h; injection h with he; injection he with he; subst he; rfl), hdec]
  unfold machineTop
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s hoff]
  have hinner : (do
      let pc ← userFetchAddr
      let fetched ← __FetchInstr pc
      userMid fetched.1 fetched.2
      (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
      PMUEvent PMU_EVENT_INST_RETIRED) s3 = .error (.User (.Error_ExceptionTaken ())) tE := by
    simp only [bind, EStateM.bind, haddr, hfetch, hmid, hde]
  have hbody : (userBody (real := real) : SailM Unit) s2 = .ok () t :=
    userBody_err real hpre hinner (execHandler_taken drawn tE) hend
  simp only [bind, EStateM.bind, hdraws, interruptCatch, sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, htpi, Bool.not_false, ↓reduceIte, hreset, hbody]

/-- Forward lifter: instruction-fetch `Error_ExceptionTaken ()` caught by `execHandler` + `userEnd`
→ `machineTop real s = .ok () t`. -/
theorem machineTop_of_fetch_exceptionTaken
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {real : Type} [SailReal real] {s s0 s1 s2 s3 s4 tE t : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc : BitVec 64}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .error (.User (.Error_ExceptionTaken ())) tE)
    (hend : userEnd tE = .ok () t) :
    machineTop real s = .ok () t := by
  unfold machineTop
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s hoff]
  have hinner : (do
      let pc ← userFetchAddr
      let fetched ← __FetchInstr pc
      userMid fetched.1 fetched.2
      (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
      PMUEvent PMU_EVENT_INST_RETIRED) s3 = .error (.User (.Error_ExceptionTaken ())) tE := by
    simp only [bind, EStateM.bind, haddr, hfetch]
  have hbody : (userBody (real := real) : SailM Unit) s2 = .ok () t :=
    userBody_err real hpre hinner (execHandler_taken drawn tE) hend
  simp only [bind, EStateM.bind, hdraws, interruptCatch, sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, htpi, Bool.not_false, ↓reduceIte, hreset, hbody]

/-- Forward lifter: async `TakePendingInterrupts` `Error_ExceptionTaken ()` caught by `topHandler`
→ `machineTop real s = .ok () t`. -/
theorem machineTop_of_async_exceptionTaken
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {real : Type} [SailReal real] {s s0 t : State} {req : InterruptReq}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t) :
    machineTop real s = .ok () t := by
  unfold machineTop
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s hoff]
  simp only [bind, EStateM.bind, hdraws, interruptCatch, sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, htpi, topHandler, pure, EStateM.pure]
  rfl

/-! ## 2. `machineTop`-lifted `LdpOffset`, `StpPre`, `StpOffset`, and scalar dichotomies -/

/-- **Full `machineTop` 3-way dichotomy for split 64-bit `LdpOffset`**
given the decoded `Mem_read__2` call at `u` and its post-read register writeback continuation `k`:
1. Commit: `value = Sail.BitVec.castWidth (high +++ low)`, exact `ReadPost`s `u → mid` (`low`) and
   `mid → fin` (`high`) directly at `fin` (so `readPost_physFrame` applies directly to `fin`),
   and `machineTop real s = .ok () t` through `k value fin`, `PMUEvent`, and `userEnd`.
2. Low-half fault: `DataAbortWitness` + full `AbortUserProjection` at target `el ∈ {EL1, EL2}`
   (`ELR`, `SPSR`, all 31 GPRs incl. `Rt`/`Rt2`, `SP_EL0`, TLS, `FPCR`/`FPSR`, low `V`, exact
   physical memory/tag frame) surviving `userEnd` into `machineTop real s = .ok () t`.
3. High-half fault: low-half `ReadPost` at `mid` (0 user data writes, `mid.regs = u.regs`),
   then `DataAbortWitness` + full `AbortUserProjection` from `mid` surviving `userEnd` into
   `machineTop real s = .ok () t`. -/
theorem machineTop_ldp_split_dichotomy
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    {real : Type} [SailReal real]
    {s s0 s1 s2 s3 s4 s5 m u : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc va : BitVec 64} {word : BitVec 32}
    {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {k : BitVec (n * 8) → State → SailM Unit}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, word) s5)
    (hmid : userMid .__A64 word s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (hstep : ∀ v fin, Mem_read__2 va n acc true false u = .ok v fin →
      ∃ x r t, (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m = .ok () x ∧
        k v fin fin = .ok () x ∧
        PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧ userEnd r = .ok () t)
    (hfault : ∀ tE, Mem_read__2 va n acc true false u = .error (.User (.Error_ExceptionTaken ())) tE →
      (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m =
        .error (.User (.Error_ExceptionTaken ())) tE)
    (scope : InScope u va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises u) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (gpr : acc.acctype = .AccessType_GPR)
    (little : runVal (BigEndian acc.acctype) u = some false)
    (readyU : CycleExecReady u) (frameU : ExecFrame u.regs)
    (hNoIT : Register.ShouldAdvanceIT.get u.regs = false)
    (hA64 : u.regs.«__ThisInstrEnc» = .__A64)
    (hTagsLow : ∀ before : State, before.regs = u.regs → before.tags = u.tags)
    (firstBacking : ∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
          ReadBacked (readHalf n) pa {u with mem := applyUpdate c.ee u.mem alt.update})
    (secondBacking : ∀ (low : BitVec (readHalf n * 8)) mid,
      ReadPost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low mid →
      InScope mid (BitVec.addInt va (readHalf n)) acc c ∧
        CycleExecReady mid ∧
        (∀ before : State, before.regs = mid.regs → before.tags = mid.tags) ∧
        ∀ alt ∈ (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
              ReadBacked (readHalf n) pa {mid with mem := applyUpdate c.ee mid.mem alt.update}) :
    (∃ value fin mid x r t, ∃ (low high : BitVec (readHalf n * 8)),
      machineTop real s = .ok () t ∧
      Mem_read__2 va n acc true false u = .ok value fin ∧
      fin.regs = u.regs ∧
      value = Sail.BitVec.castWidth (high +++ low) ∧
      ReadPost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
      ReadPost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high fin ∧
      k value fin fin = .ok () x ∧
      PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧
      userEnd r = .ok () t) ∨
    (∃ tE t, machineTop real s = .ok () t ∧ userEnd tE = .ok () t ∧
      ((DataAbortWitness u c acc true va tE ∧ AbortUserProjection u c acc true va t) ∨
        ∃ (low : BitVec (readHalf n * 8)) (mid : State),
          ReadPost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
          DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) tE ∧
          AbortUserProjection mid c acc true (BitVec.addInt va (readHalf n)) t)) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have hEntryLow : DataAbortEntryMem (AbortUserProjectionReady u c acc true va) u c acc true va :=
    dataAbort_entry_projection readyU frameU scope.aarch64 hdata hTagsLow
  have hEntryHigh : ∀ (low : BitVec (readHalf n * 8)) mid,
      ReadPost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low mid →
      DataAbortEntryMem (AbortUserProjectionReady mid c acc true (BitVec.addInt va (readHalf n)))
        mid c acc true (BitVec.addInt va (readHalf n)) := by
    intro low mid post1
    obtain ⟨scope2, ready2, tags2, _⟩ := secondBacking low mid post1
    obtain ⟨_, _, _, _, _, _, _, hregs1, _⟩ := post1
    exact dataAbort_entry_projection ready2 (hregs1 ▸ frameU) scope2.aarch64 hdata tags2
  have raw := memRead2_pairAlignedCross_retry
    (terminalLow := AbortUserProjectionReady u c acc true va)
    (terminalHigh := fun {n} _ mid tE =>
      AbortUserProjectionReady mid c acc true (BitVec.addInt va (readHalf n)) tE)
    scope data memory width aligned crosses gpr little firstBacking
    (fun low mid post1 => let h := secondBacking low mid post1; ⟨h.1, h.2.2.2⟩)
    hEntryLow hEntryHigh
  rcases raw with ⟨val, fin, mid, low, high, hok, hregs, hval, hp1, hp2⟩ | ⟨tE, herr, hterm⟩
  · obtain ⟨x, r, t, hdec, hk, hpmu, hend⟩ := hstep val fin hok
    exact Or.inl ⟨val, fin, mid, x, r, t, low, high,
      machineTop_of_decodeA64_ok hoff hdraws htpi hreset hpre haddr hfetch hmid hnoHalt hdec hpmu hend,
      hok, hregs, hval, hp1, hp2, hk, hpmu, hend⟩
  · rcases hterm with ⟨hw, hprojR⟩ | ⟨low, mid, hp1, hw, hprojR⟩
    · obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR hNoIT hA64
      exact Or.inr ⟨tE, t,
        machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
          hnoHalt (hfault tE herr) hend,
        hend, Or.inl ⟨hw, hproj⟩⟩
    · obtain ⟨_, _, _, _, _, _, _, hregs1, _⟩ := id hp1
      obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR
        (by rw [Register.ShouldAdvanceIT, hregs1]; exact hNoIT) (by rw [hregs1]; exact hA64)
      exact Or.inr ⟨tE, t,
        machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
          hnoHalt (hfault tE herr) hend,
        hend, Or.inr ⟨low, mid, hp1, hw, hproj⟩⟩

/-- **Full `machineTop` 3-way dichotomy for split `StpPre`** (lifting Part 1 `stpPre_split_dichotomy`
with full `AbortUserProjection` on low/high fault). -/
theorem machineTop_stpPre_split_dichotomy
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.Fields)
    {real : Type} [SailReal real]
    {s s0 s1 s2 s3 s4 s5 m : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc va : BitVec 64}
    {D acc : AccessDescriptor} {c : Cfg} {n : Nat} (value : BitVec (n * 8))
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.data.encode x) s5)
    (hmid : userMid .__A64 (IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.data.encode x) s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (h : PreInput x m D va acc false)
    (hcall : preCall x va acc false m (preState x m) =
      Mem_set__2 va n acc true false value (preState x m))
    (scope : InScope (preState x m) va acc c) (store : StoreAcc acc)
    (memory : MemPremises (preState x m)) (gpr : acc.acctype = .AccessType_GPR)
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) (preState x m) = some false)
    (readyP : CycleExecReady (preState x m)) (frameP : ExecFrame (preState x m).regs)
    (hNoIT : Register.ShouldAdvanceIT.get (preState x m).regs = false)
    (hA64 : (preState x m).regs.«__ThisInstrEnc» = .__A64)
    (hTagsLow : ∀ before : State, before.regs = (preState x m).regs → before.tags = (preState x m).tags)
    (firstRam : ∀ alt ∈ (translate c (memOf (preState x m)) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ (low : BitVec (8 * readHalf n)) mid,
      StorePost (preState x m) (translate c (memOf (preState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid →
      InScope mid (BitVec.addInt va (readHalf n)) acc c ∧
        CycleExecReady mid ∧
        (∀ before : State, before.regs = mid.regs → before.tags = mid.tags) ∧
        ∀ alt ∈ (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (hCommitEnd : ∀ fin mid (low high : BitVec (8 * readHalf n)),
      StorePost (preState x m) (translate c (memOf (preState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid →
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high fin →
      ∃ r t, PMUEvent PMU_EVENT_INST_RETIRED (preEnd x.Rn va fin) = .ok () r ∧ userEnd r = .ok () t) :
    (∃ fin mid r t, ∃ (low high : BitVec (8 * readHalf n)),
      machineTop real s = .ok () t ∧
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
      (∀ j < readHalf n, high.extractLsb' (8 * j) 8 = value.extractLsb' (8 * (readHalf n + j)) 8) ∧
      StorePost (preState x m) (translate c (memOf (preState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid ∧
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high fin ∧
      PMUEvent PMU_EVENT_INST_RETIRED (preEnd x.Rn va fin) = .ok () r ∧
      userEnd r = .ok () t) ∨
    (∃ tE t, machineTop real s = .ok () t ∧ userEnd tE = .ok () t ∧
      ((DataAbortWitness (preState x m) c acc true va tE ∧
        AbortUserProjection (preState x m) c acc true va t) ∨
        ∃ (low : BitVec (8 * readHalf n)) (mid : State),
          (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
          StorePost (preState x m) (translate c (memOf (preState x m)) (accessOf acc true) va)
            c.ee (readHalf n) low mid ∧
          DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) tE ∧
          AbortUserProjection mid c acc true (BitVec.addInt va (readHalf n)) t)) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have hEntryLow := dataAbort_entry_projection (c := c) (acc := acc) (aligned := true) (va := va)
    readyP frameP scope.aarch64 hdata hTagsLow
  have hEntryHigh : ∀ (low : BitVec (8 * readHalf n)) mid,
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) →
      StorePost (preState x m) (translate c (memOf (preState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid →
      DataAbortEntryMem (AbortUserProjectionReady mid c acc true (BitVec.addInt va (readHalf n)))
        mid c acc true (BitVec.addInt va (readHalf n)) := by
    intro low mid _ post1
    obtain ⟨scope2, ready2, tags2, _⟩ := secondRam low mid post1
    obtain ⟨_, _, _, _, _, _, _, hregs1, _⟩ := post1
    exact dataAbort_entry_projection ready2 (hregs1 ▸ frameP) scope2.aarch64 hdata tags2
  have raw := stpPre_split_dichotomy x m D va acc h real m.regs._PC.toNat
    (terminalLow := AbortUserProjectionReady (preState x m) c acc true va)
    (terminalHigh := fun {n} _ mid tE =>
      AbortUserProjectionReady mid c acc true (BitVec.addInt va (readHalf n)) tE)
    value hcall scope store memory gpr width aligned crosses little firstRam
    (fun low mid post1 => let r := secondRam low mid post1; ⟨r.1, r.2.2.2⟩)
    hEntryLow hEntryHigh
  rcases raw with ⟨fin, mid, low, high, hdec, hlo, hhi, hp1, hp2⟩ | ⟨tE, herr, hterm⟩
  · obtain ⟨r, t, hpmu, hend⟩ := hCommitEnd fin mid low high hp1 hp2
    exact Or.inl ⟨fin, mid, r, t, low, high,
      machineTop_of_decodeA64_ok hoff hdraws htpi hreset hpre haddr hfetch hmid hnoHalt hdec hpmu hend,
      hlo, hhi, hp1, hp2, hpmu, hend⟩
  · rcases hterm with ⟨hw, hprojR⟩ | ⟨low, mid, hlo, hp1, hw, hprojR⟩
    · obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR hNoIT hA64
      exact Or.inr ⟨tE, t,
        machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
          hnoHalt herr hend,
        hend, Or.inl ⟨hw, hproj⟩⟩
    · obtain ⟨_, _, _, _, _, _, _, hregs1, _⟩ := id hp1
      obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR
        (by rw [Register.ShouldAdvanceIT, hregs1]; exact hNoIT) (by rw [hregs1]; exact hA64)
      exact Or.inr ⟨tE, t,
        machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
          hnoHalt herr hend,
        hend, Or.inr ⟨low, mid, hlo, hp1, hw, hproj⟩⟩


/-- **Full `machineTop` 3-way dichotomy for split `StpOffset`** (lifting Part 1
`stpOffset_split_dichotomy` with full `AbortUserProjection` on low/high fault). -/
theorem machineTop_stpOffset_split_dichotomy
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    {real : Type} [SailReal real]
    {s s0 s1 s2 s3 s4 s5 m : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc va : BitVec 64}
    {D acc : AccessDescriptor} {c : Cfg} {n : Nat} (value : BitVec (n * 8))
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.data.encode x) s5)
    (hmid : userMid .__A64 (IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.data.encode x) s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (h : OffsetInput x m D va acc false)
    (hcall : offsetCall x va acc false m (offsetState x m) =
      Mem_set__2 va n acc true false value (offsetState x m))
    (scope : InScope (offsetState x m) va acc c) (store : StoreAcc acc)
    (memory : MemPremises (offsetState x m)) (gpr : acc.acctype = .AccessType_GPR)
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) (offsetState x m) = some false)
    (readyO : CycleExecReady (offsetState x m)) (frameO : ExecFrame (offsetState x m).regs)
    (hNoIT : Register.ShouldAdvanceIT.get (offsetState x m).regs = false)
    (hA64 : (offsetState x m).regs.«__ThisInstrEnc» = .__A64)
    (hTagsLow : ∀ before : State, before.regs = (offsetState x m).regs → before.tags = (offsetState x m).tags)
    (firstRam : ∀ alt ∈ (translate c (memOf (offsetState x m)) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ (low : BitVec (8 * readHalf n)) mid,
      StorePost (offsetState x m) (translate c (memOf (offsetState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid →
      InScope mid (BitVec.addInt va (readHalf n)) acc c ∧
        CycleExecReady mid ∧
        (∀ before : State, before.regs = mid.regs → before.tags = mid.tags) ∧
        ∀ alt ∈ (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (hCommitEnd : ∀ fin mid (low high : BitVec (8 * readHalf n)),
      StorePost (offsetState x m) (translate c (memOf (offsetState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid →
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high fin →
      ∃ x1 r t, IsaWitness.Forms.Impl.LdstKit.speTail.run fin = .ok () x1 ∧
        PMUEvent PMU_EVENT_INST_RETIRED x1 = .ok () r ∧ userEnd r = .ok () t) :
    (∃ fin mid x1 r t, ∃ (low high : BitVec (8 * readHalf n)),
      machineTop real s = .ok () t ∧
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
      (∀ j < readHalf n, high.extractLsb' (8 * j) 8 = value.extractLsb' (8 * (readHalf n + j)) 8) ∧
      StorePost (offsetState x m) (translate c (memOf (offsetState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid ∧
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high fin ∧
      IsaWitness.Forms.Impl.LdstKit.speTail.run fin = .ok () x1 ∧
      PMUEvent PMU_EVENT_INST_RETIRED x1 = .ok () r ∧
      userEnd r = .ok () t) ∨
    (∃ tE t, machineTop real s = .ok () t ∧ userEnd tE = .ok () t ∧
      ((DataAbortWitness (offsetState x m) c acc true va tE ∧
        AbortUserProjection (offsetState x m) c acc true va t) ∨
        ∃ (low : BitVec (8 * readHalf n)) (mid : State),
          (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
          StorePost (offsetState x m) (translate c (memOf (offsetState x m)) (accessOf acc true) va)
            c.ee (readHalf n) low mid ∧
          DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) tE ∧
          AbortUserProjection mid c acc true (BitVec.addInt va (readHalf n)) t)) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have hEntryLow := dataAbort_entry_projection (c := c) (acc := acc) (aligned := true) (va := va)
    readyO frameO scope.aarch64 hdata hTagsLow
  have hEntryHigh : ∀ (low : BitVec (8 * readHalf n)) mid,
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) →
      StorePost (offsetState x m) (translate c (memOf (offsetState x m)) (accessOf acc true) va)
        c.ee (readHalf n) low mid →
      DataAbortEntryMem (AbortUserProjectionReady mid c acc true (BitVec.addInt va (readHalf n)))
        mid c acc true (BitVec.addInt va (readHalf n)) := by
    intro low mid _ post1
    obtain ⟨scope2, ready2, tags2, _⟩ := secondRam low mid post1
    obtain ⟨_, _, _, _, _, _, _, hregs1, _⟩ := post1
    exact dataAbort_entry_projection ready2 (hregs1 ▸ frameO) scope2.aarch64 hdata tags2
  have raw := stpOffset_split_dichotomy x m D va acc h real m.regs._PC.toNat
    (terminalLow := AbortUserProjectionReady (offsetState x m) c acc true va)
    (terminalHigh := fun {n} _ mid tE =>
      AbortUserProjectionReady mid c acc true (BitVec.addInt va (readHalf n)) tE)
    value hcall scope store memory gpr width aligned crosses little firstRam
    (fun low mid post1 => let r := secondRam low mid post1; ⟨r.1, r.2.2.2⟩)
    hEntryLow hEntryHigh
  rcases raw with ⟨fin, mid, low, high, hdec, hlo, hhi, hp1, hp2⟩ | ⟨tE, herr, hterm⟩
  · obtain ⟨x1, r, t, hspe, hpmu, hend⟩ := hCommitEnd fin mid low high hp1 hp2
    exact Or.inl ⟨fin, mid, x1, r, t, low, high,
      machineTop_of_decodeA64_ok hoff hdraws htpi hreset hpre haddr hfetch hmid hnoHalt
        (hdec.trans hspe) hpmu hend,
      hlo, hhi, hp1, hp2, hspe, hpmu, hend⟩
  · rcases hterm with ⟨hw, hprojR⟩ | ⟨low, mid, hlo, hp1, hw, hprojR⟩
    · obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR hNoIT hA64
      exact Or.inr ⟨tE, t,
        machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
          hnoHalt herr hend,
        hend, Or.inl ⟨hw, hproj⟩⟩
    · obtain ⟨_, _, _, _, _, _, _, hregs1, _⟩ := id hp1
      obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR
        (by rw [Register.ShouldAdvanceIT, hregs1]; exact hNoIT) (by rw [hregs1]; exact hA64)
      exact Or.inr ⟨tE, t,
        machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
          hnoHalt herr hend,
        hend, Or.inr ⟨low, mid, hlo, hp1, hw, hproj⟩⟩

/-- **Full `machineTop` 2-way dichotomy for scalar non-crossing (`inQuantity16`) load**:
either commits with exact `ReadPost` (to which `readPost_physFrame` applies directly), or takes a
precise data abort with `DataAbortWitness` + full `AbortUserProjection` surviving `userEnd`. -/
theorem machineTop_scalarRead_dichotomy
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    {real : Type} [SailReal real]
    {s s0 s1 s2 s3 s4 s5 m u : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc va : BitVec 64} {word : BitVec 32}
    {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {k : BitVec (n * 8) → State → SailM Unit}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, word) s5)
    (hmid : userMid .__A64 word s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (hstep : ∀ v fin, Mem_read__2 va n acc false false u = .ok v fin →
      ∃ x r t, (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m = .ok () x ∧
        k v fin fin = .ok () x ∧
        PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧ userEnd r = .ok () t)
    (hfault : ∀ tE, Mem_read__2 va n acc false false u = .error (.User (.Error_ExceptionTaken ())) tE →
      (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m =
        .error (.User (.Error_ExceptionTaken ())) tE)
    (scope : InScope u va acc c) (data : DataLoadAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (memory : MemPremises u) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) u = some false)
    (readyU : CycleExecReady u) (frameU : ExecFrame u.regs)
    (hNoIT : Register.ShouldAdvanceIT.get u.regs = false)
    (hA64 : u.regs.«__ThisInstrEnc» = .__A64)
    (hTags : ∀ before : State, before.regs = u.regs → before.tags = u.tags)
    (ram : ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) :
    (∃ value fin x r t,
      machineTop real s = .ok () t ∧
      Mem_read__2 va n acc false false u = .ok value fin ∧
      ReadPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va) c.ee n value fin ∧
      k value fin fin = .ok () x ∧
      (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m = .ok () x ∧
      PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧
      userEnd r = .ok () t) ∨
    (∃ tE t, machineTop real s = .ok () t ∧ userEnd tE = .ok () t ∧
      DataAbortWitness u c acc (IsAligned__1 va n) va tE ∧
      AbortUserProjection u c acc (IsAligned__1 va n) va t) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have hEntry := dataAbort_entry_projection (c := c) (acc := acc) (aligned := IsAligned__1 va n)
    (va := va) readyU frameU scope.aarch64 hdata hTags
  rcases memRead2_scalar_dichotomy scope data gpr unordered memory width quantity little ram hEntry
    with ⟨val, fin, hok, hpost⟩ | ⟨tE, herr, hw, hprojR⟩
  · obtain ⟨x, r, t, hdec, hk, hpmu, hend⟩ := hstep val fin hok
    exact Or.inl ⟨val, fin, x, r, t,
      machineTop_of_decodeA64_ok hoff hdraws htpi hreset hpre haddr hfetch hmid hnoHalt hdec hpmu hend,
      hok, hpost, hk, hdec, hpmu, hend⟩
  · obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR hNoIT hA64
    exact Or.inr ⟨tE, t,
      machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
        hnoHalt (hfault tE herr) hend,
      hend, hw, hproj⟩

/-- **Full `machineTop` 2-way dichotomy for scalar non-crossing (`inQuantity16`) store**:
either commits with exact `StorePost` (to which `storePost_physFrame` applies directly), or takes a
precise data abort with `DataAbortWitness` + full `AbortUserProjection` (0 user data writes)
surviving `userEnd`. -/
theorem machineTop_scalarStore_dichotomy
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    {real : Type} [SailReal real]
    {s s0 s1 s2 s3 s4 s5 m u : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc va : BitVec 64} {word : BitVec 32}
    {n : Nat} {acc : AccessDescriptor} {c : Cfg} (value : BitVec (n * 8))
    {k : State → SailM Unit}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, word) s5)
    (hmid : userMid .__A64 word s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (hstep : ∀ fin, Mem_set__2 va n acc false false value u = .ok () fin →
      ∃ x r t, (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m = .ok () x ∧
        k fin fin = .ok () x ∧
        PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧ userEnd r = .ok () t)
    (hfault : ∀ tE, Mem_set__2 va n acc false false value u = .error (.User (.Error_ExceptionTaken ())) tE →
      (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m =
        .error (.User (.Error_ExceptionTaken ())) tE)
    (scope : InScope u va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises u) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) u = some false)
    (readyU : CycleExecReady u) (frameU : ExecFrame u.regs)
    (hNoIT : Register.ShouldAdvanceIT.get u.regs = false)
    (hA64 : u.regs.«__ThisInstrEnc» = .__A64)
    (hTags : ∀ before : State, before.regs = u.regs → before.tags = u.tags)
    (ram : ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    (∃ fin x r t,
      machineTop real s = .ok () t ∧
      Mem_set__2 va n acc false false value u = .ok () fin ∧
      StorePost u (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va)
        c.ee n (Sail.BitVec.castWidth value) fin ∧
      k fin fin = .ok () x ∧
      (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m = .ok () x ∧
      PMUEvent PMU_EVENT_INST_RETIRED x = .ok () r ∧
      userEnd r = .ok () t) ∨
    (∃ tE t, machineTop real s = .ok () t ∧ userEnd tE = .ok () t ∧
      DataAbortWitness u c acc (IsAligned__1 va n) va tE ∧
      AbortUserProjection u c acc (IsAligned__1 va n) va t) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have hEntry := dataAbort_entry_projection (c := c) (acc := acc) (aligned := IsAligned__1 va n)
    (va := va) readyU frameU scope.aarch64 hdata hTags
  rcases memSet2_scalar_dichotomy scope store gpr memory value width quantity little ram hEntry
    with ⟨fin, hok, hpost⟩ | ⟨tE, herr, hw, hprojR⟩
  · obtain ⟨x, r, t, hdec, hk, hpmu, hend⟩ := hstep fin hok
    exact Or.inl ⟨fin, x, r, t,
      machineTop_of_decodeA64_ok hoff hdraws htpi hreset hpre haddr hfetch hmid hnoHalt hdec hpmu hend,
      hok, hpost, hk, hdec, hpmu, hend⟩
  · obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR hNoIT hA64
    exact Or.inr ⟨tE, t,
      machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
        hnoHalt (hfault tE herr) hend,
      hend, hw, hproj⟩

/-! ## 3. Generic pure-form (ALU & direct branch) commit & zero-memory-mutation over `FormData.Step` -/

/-- Pure register-only `Prog` with no memory calls, no `choose`, and no `raise`. -/
inductive PureNoMem : Prog → Prop where
  | done : PureNoMem .done
  | setRegs {g fp k} : PureNoMem k → PureNoMem (.setRegs g fp k)
  | bump {site k} : PureNoMem k → PureNoMem (.bump site k)
  | skip {ks k} : PureNoMem k → PureNoMem (.skip ks k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} : (∀ a, PureNoMem (k a)) → PureNoMem (.peek f k)
  | test {c t e} : PureNoMem t → PureNoMem e → PureNoMem (.test c t e)

private theorem occLabel_ok (k : Nat) (s : State) :
    ∃ l t, (PreSail.occLabel k : SailM _) s = .ok l t ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  unfold PreSail.occLabel
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem skipSites_ok (ks : List Nat) (s : State) :
    ∃ t : State, skipSites ks s = .ok () t ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨l, u, hocc, hmu, htgu⟩ := occLabel_ok k s
    obtain ⟨t, ht, hm, htg⟩ := ih u
    refine ⟨t, ?_, hm.trans hmu, htg.trans htgu⟩
    unfold skipSites
    change EStateM.bind (PreSail.occLabel k) _ s = _
    unfold EStateM.bind
    rw [hocc]
    exact ht

/-- Any `PureNoMem` `Prog` always returns `.ok () t` with `t.mem = s.mem ∧ t.tags = s.tags`
(never raises a data abort or mutates memory/tags). -/
theorem prog_pureNoMem_run {p : Prog} (hp : PureNoMem p) (s : State) :
    ∃ t : State, p.run s = .ok () t ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  induction hp generalizing s with
  | done => exact ⟨s, rfl, rfl, rfl⟩
  | @setRegs g fp k _ ih =>
    obtain ⟨t, ht, hm, htg⟩ := ih { s with regs := g s s.regs }
    exact ⟨t, ht, hm, htg⟩
  | @bump site k _ ih =>
    obtain ⟨l, u, hocc, hmu, htgu⟩ := occLabel_ok site s
    obtain ⟨t, ht, hm, htg⟩ := ih u
    refine ⟨t, ?_, hm.trans hmu, htg.trans htgu⟩
    simp only [Prog.run, bind, EStateM.bind, hocc]
    exact ht
  | @skip ks k _ ih =>
    obtain ⟨u, hu, hmu, htgu⟩ := skipSites_ok (ks s.regs) s
    obtain ⟨t, ht, hm, htg⟩ := ih u
    refine ⟨t, ?_, hm.trans hmu, htg.trans htgu⟩
    change EStateM.bind (skipSites (ks s.regs)) _ s = _
    unfold EStateM.bind
    rw [hu]
    exact ht
  | @peek α f k _ ih =>
    exact ih (f s.regs) s
  | @test c t e _ _ iht ihe =>
    cases hc : c s with
    | true =>
      obtain ⟨u, hu, hm, htg⟩ := iht s
      refine ⟨u, ?_, hm, htg⟩
      change (if c s = true then t.run else e.run) s = .ok () u
      simp only [hc, ↓reduceIte]
      exact hu
    | false =>
      obtain ⟨u, hu, hm, htg⟩ := ihe s
      refine ⟨u, ?_, hm, htg⟩
      change (if c s = true then t.run else e.run) s = .ok () u
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hu

/-- **Generic pure-form commit & zero-memory-mutation theorem over ANY `FormData.Step` case**
(covers EVERY ALU and direct branch form with zero program-specific constants). -/
theorem form_case_pureNoMem_decodeA64 {f : Form} (d : FormData f) (hl : d.lawful = false)
    (step : d.Step) {c : Case d.Fields} (hc : c ∈ d.cases) (real : Type) [SailReal real]
    (x : d.Fields) (pc : Int) (s : State) (hu : UserReady f s) (hctx : c.ctx.Holds s.regs)
    (hpure : PureNoMem (c.prog real x)) :
    ∃ t : State, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t ∧
      t.mem = s.mem ∧ t.tags = s.tags := by
  simp only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] at step
  rw [step c hc real x pc s hu hctx]
  obtain ⟨t, ht, hm, htg⟩ := prog_pureNoMem_run hpure s
  exact ⟨t, ht, hm, htg⟩

/-- **Generic `machineTop` commit lifter for any `PureNoMem` `FormData.Step` case (ALU & branch)**:
lifts any pure form directly to `machineTop real s = .ok () t` with `y.mem = m.mem ∧ y.tags = m.tags`
and `Register.BTypeNext.get t.regs = 0#2`. -/
theorem machineTop_pureNoMem_commit
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {f : Form} (d : FormData f) (hl : d.lawful = false) (step : d.Step)
    {c : Case d.Fields} (hc : c ∈ d.cases)
    {real : Type} [SailReal real]
    {s s0 s1 s2 s3 s4 s5 m : State} {req : InterruptReq} {drawn : __InstrEnc × BitVec 32}
    {pc : BitVec 64} (x : d.Fields)
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, d.encode x) s5)
    (hmid : userMid .__A64 (d.encode x) s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (hu : UserReady f m) (hctx : c.ctx.Holds m.regs) (hpure : PureNoMem (c.prog real x))
    (hEnd : ∀ y, (c.prog real x).run m = .ok () y →
      ∃ r t, PMUEvent PMU_EVENT_INST_RETIRED y = .ok () r ∧ userEnd r = .ok () t) :
    ∃ y r t, machineTop real s = .ok () t ∧
      (c.prog real x).run m = .ok () y ∧
      (__DecodeA64 (real := real) m.regs._PC.toNat (d.encode x) : SailM Unit) m = .ok () y ∧
      y.mem = m.mem ∧ y.tags = m.tags ∧
      PMUEvent PMU_EVENT_INST_RETIRED y = .ok () r ∧
      userEnd r = .ok () t ∧ Register.BTypeNext.get t.regs = 0#2 := by
  have hstepEq : (__DecodeA64 (real := real) m.regs._PC.toNat (d.encode x) : SailM Unit) m =
      (c.prog real x).run m := by
    simp only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] at step
    exact step c hc real x m.regs._PC.toNat m hu hctx
  obtain ⟨y, hrun, hm, htg⟩ := prog_pureNoMem_run hpure m
  have hdec : (__DecodeA64 (real := real) m.regs._PC.toNat (d.encode x) : SailM Unit) m = .ok () y :=
    hstepEq.trans hrun
  obtain ⟨r, t, hpmu, hend⟩ := hEnd y hrun
  exact ⟨y, r, t,
    machineTop_of_decodeA64_ok hoff hdraws htpi hreset hpre haddr hfetch hmid hnoHalt hdec hpmu hend,
    hrun, hdec, hm, htg, hpmu, hend, userEnd_ok_btypeNext hend⟩

end IsaWitness.Release.Export.TwoRunMachineTop
