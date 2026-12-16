/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.SinglePE
public import IsaWitness.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.RunB7

/-!
# Generic L1 Hardware Conformance Statement & Consumer-First W1 Interface (D1629/D1631)

100% chip-agnostic (zero chip names, no Lean `axiom`, zero `sorry`):

- `HwRun`: abstract hardware run record aligned with `OSWitness.Deploy.RealRun`
  at the event-trace boundary (refined by AX-bridge `O-B3a`).
- `Realizes`: named L1 realization predicate (NOT a free caller parameter of
  `Conforms`; refined by AX-bridge `O-B3a`).
- `Conforms`: ONE generic L1 hardware conformance statement for ANY admissible
  chip configuration `C : ChipMemConfig` (mixed-size is `C.variant.mixed`),
  parameterized only by the deployment's G-exec-gated `Executes : HwRun → Prop`.
- `seqAArch64_memory_of_conforms`: consumer-first W1 split theorem showing
  `Conforms C Executes` + L1 T1 (`SinglePE.singlePE_consistent_implies_sequential`)
  + explicit named OPEN obligations (`O-B3a`, `O-B3b`, `O-B3c`, `O-Linux`) imply
  sequential single-PE memory semantics and the memory portion of `SeqAArch64`.

## C2 Premise List (Observed-Trace Bridge, D1631 / D1684)

* `SingleThread` (`tr.singleThreaded` / `SinglePE.SinglePEExec`): single-PE execution
  with no concurrent threads or DMA agents. `ConformsTraceV2` over Sail-format
  single-agent traces is claimed only for single-agent deployments (another thread
  or DMA writing a read byte is not in `x.log` and makes the premise false).
* `HwISA` (Doug D1684; `Bridge.HwISA p x s0 m'`,
  `IsaWitness.Std.MemModel.Bridge.ExecRun`): the hardware ran the Sail cycle `p`
  from its initial architectural state `s0` with some memory `m'`. That run logged
  the trace's log, its explicit read bytes (replayed from `m'`) are the trace's
  observations, and its other reads agree with the trace's memory (`Side`).
  `Side`'s scope: instruction fetches and translation-table walks are not events of
  the cat port, so no consistency axiom constrains them. `Side` therefore excludes
  self- or cross-modifying code without the `IC` + `ISB` protocol, stale-TLB or
  walk-incoherence effects, and concurrent DMA / IOMMU masters (per D1629, these
  premises are chip-agnostic here and discharged at L2 for GB10). With
  `Cat.Consistent` and `ReadLogged`, it gives
  `UserCycleSCRun` (`Bridge.topLevel_userCycleSCRun`): the Sail cycle from `s0`
  with the trace's memory is the hardware's run (result and final state up to the
  memory replay) and logs the trace's log.

## Run level: O-RunChain and O-OSAtomic (Doug D1724, option A)

The per-trace `LinuxTraceStepAtomicityObligation` (O-Linux) is quantified over ONE cycle trace,
so it cannot carry a run-level `SeqAArch64Memory` (reviewer-2, `docs/memmodel/O-LINUX.md`). It is
kept for compatibility. The run-level replacement is the generic carrier `HwRunTrace` (cycle traces
and atomic OS/environment steps with their byte writes), with O-Linux split per the
generic-over-OS rule:
* `RunChainObligation` (O-RunChain, generic, no OS content): each cycle starts from the memory the
  previous steps left (`memAt`). NAMED under option A; option B (`docs/memmodel/O-LINUX-B.md`)
  would prove it from multi-agent C2 + `BlocksAtBoundaries`.
* `OSAtomicObligation` (O-OSAtomic): every atomic step of an executed run satisfies the OS
  contract's step relation `StepOK` (a parameter; Linux: OSWitness `KernelStep ∨ EnvAtomicStep`).
  NAMED; the Linux instance's evidence is kernel source + probes 5a/5b.
The trace format supplies a cycle's start and end memory (`startMem`, `endMem`); for Sail-format
traces they are the trace memory and its replay (AX bridge).

* `O-RunChain` (Doug D1724, option A; `RunChainObligation`): each cycle of an executed run starts
  from the memory the previous steps left; equivalently, no external write lands inside a cycle
  relative to its reads. Evidence and the list of kernel/environment-written locations read at
  EL0: `docs/memmodel/GB10-C2-LEDGER.md` §5.
* `O-OSAtomic` (Doug D1724; `OSAtomicObligation StepOK`): every atomic step of an executed run
  satisfies the OS contract's `StepOK` (Linux: `KernelStep ∨ EnvAtomicStep`). Evidence: §5.
  In `Release.Export.MemModelRun.seqAArch64_memory_of_run`, both are restated, not proved; only
  the per-cycle `UserCycleSCRun` is proved.

> **Consumer-site note (Reviewer-2 C2 MED)**: `UserCycleSCRun` and
> `SeqAArch64Memory` are caller-chosen predicates at L1 until `OSWitness`
> instantiates them to the concrete EL0 user-cycle and `SeqAArch64` memory
> definitions and discharges `O-B3a`, `O-B3b`, `O-B3c`, and `O-Linux`.
-/
namespace IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- **Consumer-First W1 Split Theorem (D1631)**:
    Generic chip conformance (`Conforms C Executes`) + L1 T1 (`SinglePE`) +
    explicit named OPEN obligations (`O-B3a`, `O-B3b`, `O-B3c`, `O-Linux`)
    imply sequential single-PE semantics (`SinglePE.Sequential`) and
    `SeqAArch64Memory` for every single-threaded executed run.
    Note: `UserCycleSCRun` and `SeqAArch64Memory` are caller-chosen at L1 until
    `OSWitness` instantiates them. -/
theorem seqAArch64_memory_of_conforms
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwRun → Prop)
    (hC2 : Conforms C Executes)
    (hB3a : BridgeRealizesObligation C.variant Executes)
    (hB3b : BridgeSinglePEObligation C.variant Executes)
    (hB3c : BridgeUserSCRunObligation C.variant UserCycleSCRun)
    (hLinux : LinuxStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ x : HwRun, Executes x → x.singleThreaded →
      SinglePE.Sequential C.variant x.exec ∧ SeqAArch64Memory x := by
  intro x hx hst
  have _ := hB3a x hx
  rcases hC2 x hx with ⟨ex, ⟨hex, hwf⟩, hcons⟩
  subst hex
  rcases hB3b x hx hst with ⟨hsp⟩
  have hseq : SinglePE.Sequential C.variant x.exec :=
    SinglePE.singlePE_consistent_implies_sequential C.variant x.exec hsp hwf hcons
  have hsc : UserCycleSCRun x := hB3c x hseq
  exact ⟨hseq, hLinux x hx hst hsc⟩


/-- **Consumer-First W1 Split Theorem over Observed Traces (`HwTrace`, A1/A2)**:
    Generic trace conformance (`ConformsTrace C Executes`) + L1 T1 (`SinglePE`)
    + named OPEN trace obligations (`O-B3b`, `O-B3c`, `O-Linux`) imply a
    consistent, sequential realizing execution and `SeqAArch64Memory tr` for
    every single-threaded executed trace. -/
theorem seqAArch64_memory_of_conformsTrace
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwTrace → Prop)
    (hC2 : ConformsTrace C Executes)
    (hB3b : BridgeTraceSinglePEObligation C.variant Executes)
    (hB3c : BridgeTraceUserSCRunObligation C.variant UserCycleSCRun)
    (hLinux : LinuxTraceStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ tr : HwTrace, Executes tr → tr.singleThreaded →
      (∃ ex : CandidateExec tr.carrier,
        RealizesTrace C.variant tr ex ∧ SinglePE.Sequential C.variant ex) ∧
      SeqAArch64Memory tr := by
  intro tr htr hst
  rcases hC2 tr htr with ⟨ex, hreal, hcons⟩
  rcases hB3b tr ex htr hst hreal with ⟨hsp⟩
  have hwf : ex.WellFormed C.variant := hreal.2.2.2.2.2.2.2.2.2.2.2
  have hseq : SinglePE.Sequential C.variant ex :=
    SinglePE.singlePE_consistent_implies_sequential C.variant ex hsp hwf hcons
  have hsc : UserCycleSCRun tr := hB3c tr ex hreal hseq
  exact ⟨⟨ex, hreal, hseq⟩, hLinux tr htr hst hsc⟩

/-- **Consumer-First W1 Split Theorem over Observed Traces (`HwTrace`, V2)**:
    `ConformsTraceV2` (with `rf`-total `RealizesTraceV2`) + L1 T1 (`SinglePE`)
    + named OPEN obligations (`O-B3b` V2, `O-B3c` V2, `O-Linux`) imply a
    consistent, sequential `rf`-total realizing execution and
    `SeqAArch64Memory tr` for every single-threaded executed trace. -/
theorem seqAArch64_memory_of_conformsTraceV2
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwTrace → Prop)
    (hC2 : ConformsTraceV2 C Executes)
    (hB3b : BridgeTraceSinglePEObligationV2 C.variant Executes)
    (hB3c : BridgeTraceUserSCRunObligationV2 C.variant UserCycleSCRun)
    (hLinux : LinuxTraceStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ tr : HwTrace, Executes tr → tr.singleThreaded →
      (∃ ex : CandidateExec tr.carrier,
        RealizesTraceV2 C.variant tr ex ∧ SinglePE.Sequential C.variant ex) ∧
      SeqAArch64Memory tr := by
  intro tr htr hst
  rcases hC2 tr htr with ⟨ex, hreal, hcons⟩
  rcases hB3b tr ex htr hst hreal with ⟨hsp⟩
  have hwf : ex.WellFormed C.variant := hreal.1.2.2.2.2.2.2.2.2.2.2.2
  have hseq : SinglePE.Sequential C.variant ex :=
    SinglePE.singlePE_consistent_implies_sequential C.variant ex hsp hwf hcons
  have hsc : UserCycleSCRun tr := hB3c tr ex hreal hseq
  exact ⟨⟨ex, hreal, hseq⟩, hLinux tr htr hst hsc⟩

private def wEvR0 : Event :=
  { kind := .read, tid := some 0, loc := some (0#64), size := 1, val := (0x42#8).zeroExtend 64 }

private def wEvR1 : Event :=
  { kind := .read, tid := some 0, loc := some (1#64), size := 1, val := (0#8).zeroExtend 64 }

private noncomputable def wTr : HwTrace where
  carrier := Bool
  base :=
    { ev := fun b => if b then wEvR1 else wEvR0
      po := fun a b => a = false ∧ b = true
      rf := rEmpty
      co := rEmpty
      rmw := rEmpty
      amo := rEmpty
      lxsx := rEmpty
      sm := rEmpty
      iicoData := rEmpty
      iicoCtrl := rEmpty
      iicoOrder := rEmpty }
  obs := fun b => if b then (0#8).zeroExtend 64 else (0x42#8).zeroExtend 64
  singleThreaded := True

private noncomputable def wRun : HwRunTrace where
  init := fun _ => 0#8
  steps := [.atomic .env [(0#64, 0x42#8)], .cycle wTr]

private noncomputable def wW0 : RunEv wRun := RunEv.step ⟨0, by decide⟩ ⟨0, by decide⟩
private noncomputable def wR0 : RunEv wRun := RunEv.step ⟨1, by decide⟩ ⟨false, rfl⟩
private noncomputable def wR1 : RunEv wRun := RunEv.step ⟨1, by decide⟩ ⟨true, rfl⟩

private noncomputable def wEx : CandidateExec (RunEv wRun) where
  ev := runBaseEv wRun
  po := runPo wRun
  rf := fun w r => (w = wW0 ∧ r = wR0) ∨ (w = RunEv.init 1#64 ∧ r = wR1)
  co := fun a b => a = RunEv.init 0#64 ∧ b = wW0
  rmw := liftCycleRel wRun (fun t => t.base.rmw)
  amo := liftCycleRel wRun (fun t => t.base.amo)
  lxsx := liftCycleRel wRun (fun t => t.base.lxsx)
  sm := liftCycleRel wRun (fun t => t.base.sm)
  iicoData := liftCycleRel wRun (fun t => t.base.iicoData)
  iicoCtrl := liftCycleRel wRun (fun t => t.base.iicoCtrl)
  iicoOrder := liftCycleRel wRun (fun t => t.base.iicoOrder)

private noncomputable def wRank : RunEv wRun → Nat
  | .init _ => 0
  | .step ⟨0, _⟩ _ => 1
  | .step ⟨1, _⟩ ⟨false, _⟩ => 2
  | .step ⟨1, _⟩ ⟨true, _⟩ => 3

private theorem wEv_cases (e : RunEv wRun) :
    (∃ a, e = RunEv.init a) ∨ e = wW0 ∨ e = wR0 ∨ e = wR1 := by
  cases e with
  | init a => exact .inl ⟨a, rfl⟩
  | step i x =>
    rcases i with ⟨n, hn⟩
    match n, hn, x with
    | 0, _, ⟨0, _⟩ => exact .inr (.inl rfl)
    | 1, _, ⟨false, _⟩ => exact .inr (.inr (.inl rfl))
    | 1, _, ⟨true, _⟩ => exact .inr (.inr (.inr rfl))

private theorem wEx_noLift (a b : RunEv wRun) :
    ¬ wEx.rmw a b ∧ ¬ wEx.amo a b ∧ ¬ wEx.lxsx a b ∧ ¬ wEx.sm a b ∧
    ¬ wEx.iicoData a b ∧ ¬ wEx.iicoCtrl a b ∧ ¬ wEx.iicoOrder a b := by
  have h0 : ∀ (rel : ∀ t : HwTrace, Rel t.carrier),
      (∀ x y, ¬ rel wTr x y) → ¬ liftCycleRel wRun rel a b := by
    intro rel hrel h
    cases a with
    | init _ => exact h
    | step i1 e1 =>
      cases b with
      | init _ => exact h
      | step i2 e2 =>
        simp only [liftCycleRel] at h
        split at h
        · rename_i heq; subst heq
          rcases i1 with ⟨n, hn⟩
          match n, hn, e1, e2 with
          | 0, _, _, _ => exact h
          | 1, _, ⟨x, _⟩, ⟨y, _⟩ => exact hrel x y h
        · exact h
  exact ⟨h0 _ (fun _ _ h => h), h0 _ (fun _ _ h => h), h0 _ (fun _ _ h => h),
    h0 _ (fun _ _ h => h), h0 _ (fun _ _ h => h), h0 _ (fun _ _ h => h),
    h0 _ (fun _ _ h => h)⟩

private theorem wEx_po_iff (a b : RunEv wRun) : wEx.po a b ↔ a = wR0 ∧ b = wR1 := by
  constructor
  · intro h
    cases a with
    | init _ => exact h.elim
    | step i1 e1 =>
      cases b with
      | init _ => exact h.elim
      | step i2 e2 =>
        rcases i1 with ⟨n1, hn1⟩; rcases i2 with ⟨n2, hn2⟩
        match n1, hn1, e1, n2, hn2, e2 with
        | 0, _, ⟨0, _⟩, 0, _, ⟨0, _⟩ => simp [wEx, runPo, stepPo, wRun] at h
        | 0, _, ⟨0, _⟩, 1, _, ⟨_, _⟩ => simp [wEx, runPo, wRun] at h
        | 1, _, ⟨_, _⟩, 0, _, ⟨0, _⟩ => simp [wEx, runPo, wRun] at h
        | 1, _, ⟨b1, _⟩, 1, _, ⟨b2, _⟩ =>
          simp only [wEx, runPo, ↓reduceDIte, stepPo, wRun, wTr] at h
          rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- Non-vacuity witness for Option B on a 2-step multi-agent run:
step 0 is an external `.env` atomic write to address `0#64` (value `0x42`), and step 1 is a user
cycle with two reads: one reading `0#64` (observing `0x42` via `rfe` from step 0) and one reading
an unrelated address `1#64` (observing `0x00` from `init 1#64`). Jointly witnesses
`RealizesRunV2`, `Cat.Consistent`, and `BlocksAtBoundaries`. -/
theorem realizesRunV2_nonempty_witness (v : Variant) :
    ∃ (R : HwRunTrace) (ex : CandidateExec (RunEv R)),
      R.steps.length = 2 ∧
      RealizesRunV2 v R ex ∧ Cat.Consistent v ex ∧ BlocksAtBoundaries v R ex := by
  have hev_w0 : wEx.ev wW0 =
      { kind := .write, isInit := false, tid := some 1, loc := some 0#64, size := 1,
        val := (0x42#8).zeroExtend 64 } := rfl
  have hev_r0 : wEx.ev wR0 = wEvR0 := rfl
  have hev_r1 : wEx.ev wR1 = wEvR1 := rfl
  have hloc_iw : wEx.locRel v (RunEv.init 0#64) wW0 := by
    unfold CandidateExec.locRel; rw [hev_w0]; split <;> decide
  have hloc_wr0 : wEx.locRel v wW0 wR0 := by
    unfold CandidateExec.locRel; rw [hev_w0, hev_r0]; split <;> decide
  have hloc_ir1 : wEx.locRel v (RunEv.init 1#64) wR1 := by
    unfold CandidateExec.locRel; rw [hev_r1]; split <;> decide
  have hno_loc_r0r1 : ¬ wEx.locRel v wR0 wR1 := by
    unfold CandidateExec.locRel; rw [hev_r0, hev_r1]; split <;> decide
  have hloc_ii : ∀ a1 a2 : Addr, wEx.locRel v (RunEv.init a1) (RunEv.init a2) → a1 = a2 := by
    intro a1 a2 hl
    unfold CandidateExec.locRel at hl
    simp only [wEx, runBaseEv] at hl
    split at hl
    · simp only [Event.overlapsLoc, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact BitVec.eq_of_toNat_eq (by omega)
    · simp only [Event.sameExactLoc, beq_iff_eq] at hl; exact hl
  have hloc_iw_a : ∀ a : Addr, wEx.locRel v (RunEv.init a) wW0 → a = 0#64 := by
    intro a hl
    unfold CandidateExec.locRel at hl
    rw [hev_w0] at hl
    simp only [wEx, runBaseEv] at hl
    split at hl
    · simp only [Event.overlapsLoc, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact BitVec.eq_of_toNat_eq (by omega)
    · simp only [Event.sameExactLoc, beq_iff_eq] at hl; exact hl
  have hloc_wi_a : ∀ a : Addr, wEx.locRel v wW0 (RunEv.init a) → a = 0#64 := by
    intro a hl
    unfold CandidateExec.locRel at hl
    rw [hev_w0] at hl
    simp only [wEx, runBaseEv] at hl
    split at hl
    · simp only [Event.overlapsLoc, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact BitVec.eq_of_toNat_eq (by omega)
    · simp only [Event.sameExactLoc, beq_iff_eq] at hl; exact hl.symm
  have hwf : wEx.WellFormed v :=
    { rf_type := by
        rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by simp [CandidateExec.W, CandidateExec.setOf, hev_w0, Event.isW],
            by simp [CandidateExec.R, CandidateExec.setOf, hev_r0, wEvR0, Event.isR], hloc_wr0⟩
        · exact ⟨by simp [CandidateExec.W, CandidateExec.setOf, wEx, runBaseEv, Event.isW],
            by simp [CandidateExec.R, CandidateExec.setOf, hev_r1, wEvR1, Event.isR], hloc_ir1⟩
      rf_func := by
        rintro w1 w2 r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
          first | rfl | cases h
      co_loc := by
        rintro a b ⟨rfl, rfl⟩
        exact ⟨by simp [CandidateExec.W, CandidateExec.setOf, wEx, runBaseEv, Event.isW],
          by simp [CandidateExec.W, CandidateExec.setOf, hev_w0, Event.isW], hloc_iw⟩
      co_irrefl := by rintro a ⟨h1, h2⟩; rw [h1] at h2; cases h2
      co_trans := by rintro a b c ⟨_, h1⟩ ⟨h2, _⟩; rw [h1] at h2; cases h2
      co_total_same_loc := by
        intro w1 w2 hw1 hw2 hl hne
        rcases wEv_cases w1 with ⟨a1, rfl⟩ | rfl | rfl | rfl
        · rcases wEv_cases w2 with ⟨a2, rfl⟩ | rfl | rfl | rfl
          · exact (hne (congrArg RunEv.init (hloc_ii a1 a2 hl))).elim
          · exact .inl ⟨congrArg RunEv.init (hloc_iw_a a1 hl), rfl⟩
          · simp [CandidateExec.W, CandidateExec.setOf, hev_r0, wEvR0, Event.isW] at hw2
          · simp [CandidateExec.W, CandidateExec.setOf, hev_r1, wEvR1, Event.isW] at hw2
        · rcases wEv_cases w2 with ⟨a2, rfl⟩ | rfl | rfl | rfl
          · exact .inr ⟨congrArg RunEv.init (hloc_wi_a a2 hl), rfl⟩
          · exact (hne rfl).elim
          · simp [CandidateExec.W, CandidateExec.setOf, hev_r0, wEvR0, Event.isW] at hw2
          · simp [CandidateExec.W, CandidateExec.setOf, hev_r1, wEvR1, Event.isW] at hw2
        · simp [CandidateExec.W, CandidateExec.setOf, hev_r0, wEvR0, Event.isW] at hw1
        · simp [CandidateExec.W, CandidateExec.setOf, hev_r1, wEvR1, Event.isW] at hw1
      rmw_type := fun a b h => ((wEx_noLift a b).1 h).elim }
  have hreal : RealizesRunV2 v wRun wEx := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hwf⟩
    · rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
    · intro r hr
      rcases wEv_cases r with ⟨a, rfl⟩ | rfl | rfl | rfl
      · simp [CandidateExec.R, CandidateExec.setOf, wEx, runBaseEv, Event.isR] at hr
      · simp [CandidateExec.R, CandidateExec.setOf, hev_w0, Event.isR] at hr
      · exact ⟨wW0, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨RunEv.init 1#64, .inr ⟨rfl, rfl⟩⟩
    · rintro a b ⟨_, rfl⟩; rfl
  have hrf_rank : ∀ a b, wEx.rf a b → wRank a < wRank b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hco_rank : ∀ a b, wEx.co a b → wRank a < wRank b := by
    rintro a b ⟨rfl, rfl⟩; decide
  have hnoFr : ∀ a b, ¬ wEx.fr a b := by
    rintro a b ⟨w, hrf, hco⟩
    rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hco.1
    · rcases hco with ⟨h, _⟩; injection h with h'; cases h'
  have hca_rank : ∀ a b, wEx.ca a b → wRank a < wRank b := by
    rintro a b (h | h); exact (hnoFr a b h).elim; exact hco_rank a b h
  have hnoSca : ∀ a b, ¬ wEx.scaClass a b := by
    rintro a b ⟨_, ⟨_, _, hsm⟩, _⟩; exact (wEx_noLift _ _).2.2.2.1 hsm
  have hobs_rank : ∀ a b, Cat.obs wEx a b → wRank a < wRank b := by
    rintro a b (⟨c, h1, h2⟩ | ⟨c, h1, h2⟩)
    · have hcb : c = b := by rcases h2 with h2 | rfl; exact (hnoSca c b h2).elim; rfl
      subst hcb
      rcases h1 with ⟨_, ⟨_, ⟨rfl, _⟩, hrf, _⟩, rfl, _⟩ | ⟨_, ⟨_, ⟨rfl, _⟩, hca, _⟩, rfl, _⟩
      · exact hrf_rank _ _ hrf
      · exact hca_rank _ _ hca
    · have hcb : c = b := by rcases h2 with h2 | rfl; exact (hnoSca c b h2).elim; rfl
      subst hcb
      rcases h1 with ⟨_, ⟨_, ⟨rfl, _⟩, hrf, _⟩, rfl, _⟩ | ⟨_, ⟨_, ⟨rfl, _⟩, hca, _⟩, rfl, _⟩
      · exact hrf_rank _ _ hrf
      · exact hca_rank _ _ hca
  have hbd_rank : ∀ a b, boundaryOrder wRun a b → wRank a < wRank b := by
    intro a b h
    cases a with
    | init _ => exact h.elim
    | step i1 e1 =>
      cases b with
      | init _ => exact h.elim
      | step i2 e2 =>
        rcases i1 with ⟨n1, hn1⟩; rcases i2 with ⟨n2, hn2⟩
        match n1, hn1, e1, n2, hn2, e2 with
        | 0, _, ⟨0, _⟩, 1, _, ⟨false, _⟩ => simp [wRank]
        | 0, _, ⟨0, _⟩, 1, _, ⟨true, _⟩ => simp [wRank]
        | 0, _, ⟨0, _⟩, 0, _, ⟨0, _⟩ => exact (Nat.lt_irrefl 0 h.1).elim
        | 1, _, ⟨_, _⟩, 0, _, ⟨0, _⟩ => exact (Nat.not_lt_zero 1 h.1).elim
        | 1, _, ⟨_, _⟩, 1, _, ⟨_, _⟩ => exact (Nat.lt_irrefl 1 h.1).elim
  have hnoSameLocPo : ∀ a b, ¬ (wEx.po a b ∧ Cat.sameLoc v wEx a b) := by
    intro a b ⟨hp, hl⟩
    obtain ⟨rfl, rfl⟩ := (wEx_po_iff a b).1 hp
    rcases hl with ⟨_, ⟨_, ⟨rfl, _⟩, hloc⟩, rfl, _⟩ | ⟨_, ⟨_, ⟨rfl, _⟩, hloc⟩, rfl, _⟩ <;>
      exact hno_loc_r0r1 hloc
  have hpo_rank : ∀ a b, wEx.po a b → wRank a < wRank b := by
    intro a b h; obtain ⟨rfl, rfl⟩ := (wEx_po_iff a b).1 h; simp [wRank, wR0, wR1]
  let hlo : SinglePE.LocalOrd v wEx :=
    { no_tag := by
        intro a; rcases wEv_cases a with ⟨x, rfl⟩ | rfl | rfl | rfl
        · simp [CandidateExec.Tag, CandidateExec.setOf, wEx, runBaseEv]
        · simp [CandidateExec.Tag, CandidateExec.setOf, hev_w0]
        · simp [CandidateExec.Tag, CandidateExec.setOf, hev_r0, wEvR0]
        · simp [CandidateExec.Tag, CandidateExec.setOf, hev_r1, wEvR1]
      ord := fun a b => wRank a < wRank b
      ord_trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2
      po_sub_ord := hpo_rank
      iicoData_sub_ord := fun a b h => ((wEx_noLift a b).2.2.2.2.1 h).elim
      iicoCtrl_sub_ord := fun a b h => ((wEx_noLift a b).2.2.2.2.2.1 h).elim
      iicoOrder_sub_ord := fun a b h => ((wEx_noLift a b).2.2.2.2.2.2 h).elim
      rmw_sub_ord := fun a b h => ((wEx_noLift a b).1 h).elim
      sm_comp_ord := fun _ b c _ h => ((wEx_noLift b c).2.2.2.1 h).elim }
  have hhw_rank : ∀ a b, Cat.hwReqs v wEx a b → wRank a < wRank b := by
    intro a b h
    rcases h with h | h
    · exact SinglePE.localHwReqs_sub_ord v wEx hlo a b h
    · rcases h with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, hp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact (hnoSameLocPo _ _ hp).elim
  have hob_rank : ∀ a b, Cat.ob v wEx a b → wRank a < wRank b := by
    intro a b h
    induction h with
    | single h => rcases h with h | h; exact hhw_rank _ _ h; exact hobs_rank _ _ h
    | tail _ h ih =>
      rcases h with h | h
      · exact Nat.lt_trans ih (hhw_rank _ _ h)
      · exact Nat.lt_trans ih (hobs_rank _ _ h)
  have hbb_rank : ∀ a b,
      rPlus (rUnion (Cat.ob v wEx) (boundaryOrder wRun)) a b → wRank a < wRank b := by
    intro a b h
    induction h with
    | single h => rcases h with h | h; exact hob_rank _ _ h; exact hbd_rank _ _ h
    | tail _ h ih =>
      rcases h with h | h
      · exact Nat.lt_trans ih (hob_rank _ _ h)
      · exact Nat.lt_trans ih (hbd_rank _ _ h)
  have hbb : BlocksAtBoundaries v wRun wEx := fun a ha => Nat.lt_irrefl _ (hbb_rank a a ha)
  have hcons : Cat.Consistent v wEx := by
    refine ⟨fun a ha => Nat.lt_irrefl _ (hob_rank a a ha), ?_, ?_, ?_⟩
    · rintro a ⟨b, hpo, _⟩
      rcases hpo with (⟨_, ⟨_, _, hp⟩, _⟩ | ⟨_, ⟨_, _, hr⟩, _⟩) | ⟨_, ⟨_, _, hp⟩, _⟩
      · exact hnoSameLocPo _ _ hp
      · exact (wEx_noLift _ _).1 hr
      · exact hnoSameLocPo _ _ hp
    · rintro a ⟨b, hpo, _⟩
      rcases hpo with (⟨_, ⟨_, _, hp⟩, _⟩ | ⟨_, ⟨_, _, hp⟩, _⟩) | ⟨_, ⟨_, _, hp⟩, _⟩ <;>
        exact hnoSameLocPo _ _ hp
    · rintro a b ⟨⟨hrmw, _⟩, _⟩; exact (wEx_noLift a b).1 hrmw
  exact ⟨wRun, wEx, rfl, hreal, hcons, hbb⟩

end
end IsaWitness.Std.MemModel.Conformance
