/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleL2Sat
public import IsaWitness.Chip.GB10.CycleL2Cfg
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
public import IsaWitness.Std.Cycle.Proof.S3StoreCross
public import IsaWitness.Std.Cycle.Proof.S3StoreSimd
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import IsaWitness.Std.Arch.Fetch.FetchWord
import IsaWitness.Std.Arch.Fetch.FetchTransport
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-!
# An out-of-range-VA EL0 data access on the GB10 mapped state

Shared witness for the satisfiability proofs of the S3 memory call obligations whose per-chunk premises
quantify over every state with the call's registers. The state is launch-1's backed GB10 mapped state
`CycleL2Sat.Mapped.st false` (`Mapped.dataBacked`). The address `B + k` (`k < 32`) lies outside the configured
input range (`vaOutOfRange`), so its walk faults at level 0 without reading memory, whatever the memory holds
(`reads_oor`, `faults_oor`, `noOk_oor`). With `inv_of_regs` (`ExecInvW [] t t` at every state with the call
registers) and `inScope_noReads`, a chunk store at `B + k` aborts at every such state (`set1_error`).
The declarations keep the namespace `S3StoreCallsSat` they were first written in, so its importers are unaffected.
-/


open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat

public section

namespace IsaWitness.Chip.GB10.S3StoreCallsSat
set_option autoImplicit false


/-- The call state and instruction start: launch-1's backed GB10 mapped state. -/
noncomputable def s0 : State := Mapped.st false
noncomputable def c0 : Translate.Cfg := Mapped.wCfg false

/-! ## The state is a call state -/

theorem s0_urc : UserReadyCycle s0 := by
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := Mapped.st_cfg (u := false)
  exact GB10.CycleL2Cfg.gb10_userReadyCycle s0 m k emu el0 a64 see

set_option maxRecDepth 100000 in
theorem s0_ready : CycleExecReady s0 := by
  have u := s0_urc
  have btt : BttNotReset s0.regs := fun h => by cases h
  have ns : NonSecureCycle s0.regs :=
    ⟨by decide +kernel, by unfold IsaWitness.Std.Regime.haveEL; decide +kernel, by decide +kernel⟩
  have user : Debug.UserCtx s0 := Debug.UserCtx.mk (el0 := u.el0) (aarch64 := u.aarch64)
    (aa64el0 := u.aa64el0) (noAArch32Above := u.noAArch32Above) (securityEncoding := u.securityEncoding)
    (pmuCounters := u.census.pmuCounters)
  exact (cycleExecReady_iff _).2
    ⟨UserView.StepReady.mk (off := u.cfg.debugOff) (user := user) (cycle := u.cfg.cycleReady) (btt := btt), ns⟩

set_option maxRecDepth 100000 in
theorem s0_frame : ExecFrame s0.regs :=
  ⟨⟨IsaWitness.Std.Exception.EntryLivenessConfig.intro s0_urc.aa64el0 (by decide +kernel) s0_urc.noAArch32Above
     (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
     s0_urc.implementationParameters, by decide +kernel, by decide +kernel⟩,
   UserView.thisInstrA64_iff.2 rfl⟩

theorem s0_kernel : KernelMaintainedCfg s0.regs := (Mapped.st_cfg (u := false)).2.1

theorem s0_it : Register.ShouldAdvanceIT.get s0.regs = false := by decide +kernel

/-- `ExecInvW [] t t` at every state with the call state's registers. -/
theorem inv_of_regs {t : State} (regs : t.regs = s0.regs) : ExecInvW [] t t :=
  execInvW_start [] t (UserView.Decode.cycleExecReady_sameRegs regs s0_ready) (regs ▸ s0_frame)
    (regs ▸ s0_kernel) (regs ▸ s0_it)

theorem s0_inv : ExecInvW [] s0 s0 := inv_of_regs rfl

theorem s0_memory : MemPremises s0 := Mapped.memPremises

/-! ## Out-of-range data accesses -/

/-- A walk of an out-of-range address faults at level 0 without reading memory. -/
theorem reads_oor {c : Translate.Cfg} (m : PhysMem) {acc : Access} {va : BitVec 64}
    (h : c.vaOutOfRange acc va = true) : (translate c m acc va).reads = [] := by
  unfold translate
  simp [h]

/-- `vaOutOfRange` reads the access only through `fetch`. -/
theorem oor_fetch {c : Translate.Cfg} {a b : Access} (va : BitVec 64) (h : a.fetch = b.fetch) :
    c.vaOutOfRange a va = c.vaOutOfRange b va := by
  unfold Translate.Cfg.vaOutOfRange Translate.Cfg.addrTop
  rw [h]

theorem faults_oor {c : Translate.Cfg} (m : PhysMem) {acc : Access} {va : BitVec 64}
    (h : c.vaOutOfRange acc va = true) :
    ∀ alt ∈ (translate c m acc va).alts, ∃ kind level, alt.outcome = .fault kind level := by
  unfold translate
  simp [h]

theorem noOk_oor {c : Translate.Cfg} (m : PhysMem) {acc : Access} {va : BitVec 64}
    (h : c.vaOutOfRange acc va = true) :
    ∀ alt ∈ (translate c m acc va).alts, ∀ pa a g p, alt.outcome = .ok pa a g p → False := by
  intro alt hm pa a g p hok
  obtain ⟨k, l, hf⟩ := faults_oor m h alt hm
  rw [hok] at hf
  cases hf

/-- `InScope` at a state with the same registers, for an access whose walk reads no memory there. -/
theorem inScope_noReads {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c) (regs : t.regs = s.regs)
    (reads : (translate c (memOf t) (accessOf acc true) va).reads = []) : InScope t va acc c := by
  have v1 := (cfgAt_facts scope.cfg).choose_spec.v1
  refine {
    cfg := cfgAt_some_of_regs scope.cfg regs
    el0 := scope.el0
    nonsecure := scope.nonsecure
    kind := scope.kind
    plain := scope.plain
    s1on := (runVal_regs (s1en_det c.regime v1 acc.acctype s) regs).trans scope.s1on
    execEL0 := by simpa only [regs] using scope.execEL0
    aarch64 := by simpa only [regs] using scope.aarch64
    aa64el0 := by simpa only [regs] using scope.aa64el0
    noA32 := by simpa only [regs] using scope.noA32
    curSS := (runVal_regs (css_det s) regs).trans scope.curSS
    noSPE := by simpa only [regs] using scope.noSPE
    debugQuiet := by
      have e1 := runVal_regs (gde_det s) regs
      have e2 := runVal_regs (halt_det s) regs
      simpa only [regs, e1, e2] using scope.debugQuiet
    descMem := ?_ }
  intro a ha
  rw [reads] at ha
  cases ha

/-- A data access descriptor of the mapped state's fetch descriptor, of the given kind and ordering. -/
noncomputable def dacc (kind : AccessType) (rel : Bool) : AccessDescriptor :=
  { Mapped.wAcc false with acctype := kind, read := false, write := true, relsc := rel }

def B : BitVec 64 := 0x0001000000000000#64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The out-of-range addresses `B + k` (`k < 32`) select the walked configuration and are out of range. -/
theorem oor_B (k : Nat) (hk : k < 32) :
    (B + BitVec.ofNat 64 k).getLsbD 55 = false ∧
      c0.vaOutOfRange (accessOf (dacc .AccessType_GPR false) true) (B + BitVec.ofNat 64 k) = true := by
  have : ∀ k < 32, ((B + BitVec.ofNat 64 k).getLsbD 55 = false ∧
      c0.vaOutOfRange (accessOf (dacc .AccessType_GPR false) true) (B + BitVec.ofNat 64 k) = true) := by
    decide +kernel
  exact this k hk

theorem cfg_B (k : Nat) (hk : k < 32) : cfgAt s0 (B + BitVec.ofNat 64 k) = some c0 :=
  (cfgAt_sameVARange s0 _ 0#64 (by rw [(oor_B k hk).1]; rfl)).trans Mapped.cfg_eq

theorem oorAt (k : Nat) (hk : k < 32) {kind : AccessType}
    (data : kind = .AccessType_GPR ∨ kind = .AccessType_ASIMD) (rel al : Bool) :
    c0.vaOutOfRange (accessOf (dacc kind rel) al) (B + BitVec.ofNat 64 k) = true := by
  rw [oor_fetch _ (b := accessOf (dacc .AccessType_GPR false) true)
    (by unfold accessOf dacc; rcases data with rfl | rfl <;> rfl)]
  exact (oor_B k hk).2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem s1on_kind {kind : AccessType} (data : kind = .AccessType_GPR ∨ kind = .AccessType_ASIMD) :
    runVal (AArch64_S1Enabled c0.regime kind) s0 = some true := by
  rcases data with rfl | rfl <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The store's scope at `B + k`. -/
theorem witScope (k : Nat) (hk : k < 32) {kind : AccessType}
    (data : kind = .AccessType_GPR ∨ kind = .AccessType_ASIMD) (rel : Bool) :
    InScope s0 (B + BitVec.ofNat 64 k) (dacc kind rel) c0 where
  cfg := cfg_B k hk
  el0 := Mapped.inScope.el0
  nonsecure := Mapped.inScope.nonsecure
  kind := by rcases data with h | h
             · exact .inl h
             · exact .inr (.inr h)
  plain := Mapped.inScope.plain
  s1on := s1on_kind data
  execEL0 := Mapped.inScope.execEL0
  aarch64 := Mapped.inScope.aarch64
  aa64el0 := Mapped.inScope.aa64el0
  noA32 := Mapped.inScope.noA32
  curSS := Mapped.inScope.curSS
  noSPE := Mapped.inScope.noSPE
  debugQuiet := Mapped.inScope.debugQuiet
  descMem := by
    intro a ha
    rw [reads_oor _ (oorAt k hk data rel true)] at ha
    cases ha

theorem notFetchKind {kind : AccessType} (data : kind = .AccessType_GPR ∨ kind = .AccessType_ASIMD)
    (rel : Bool) : ((dacc kind rel).acctype == .AccessType_IFETCH) = false := by
  show (kind == .AccessType_IFETCH) = false
  rcases data with rfl | rfl <;> rfl

/-- **No chunk store at `B + k` completes**, from any state with the call state's registers: its walk faults
without reading memory, so the chunk store takes the data abort. -/
theorem set1_error {t : State} (regs : t.regs = s0.regs) (k : Nat) (hk : k < 32) {kind : AccessType}
    (data : kind = .AccessType_GPR ∨ kind = .AccessType_ASIMD) (rel al pair : Bool) {n : Nat} (v : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 (B + BitVec.ofNat 64 k) n)
    (t' : State) :
    AArch64_MemSingle_set__1 (B + BitVec.ofNat 64 k) n (dacc kind rel) al pair v t ≠ .ok () t' := by
  have scope : InScope t (B + BitVec.ofNat 64 k) (dacc kind rel) c0 :=
    inScope_noReads (witScope k hk data rel) regs (reads_oor _ (oorAt k hk data rel true))
  obtain ⟨f, herr, _⟩ := memSingleSet_fault_taken_with_terminal (ReadAbortDone [] t) t _ n _ al pair v width
    quantity (by rw [regs]; exact s0_memory.lse2) (by rw [regs]; exact s0_memory.noMTE2)
    (translateData_fault_taken_mem scope data al (faults_oor _ (oorAt k hk data rel al))
      (readAbort_entry witFp (by rw [regs]; exact s0_urc.aarch64) (inv_of_regs regs) al scope
        (notFetchKind data rel)))
  intro h
  rw [herr] at h
  cases h

theorem gprData : AccessType.AccessType_GPR = .AccessType_GPR ∨
    AccessType.AccessType_GPR = .AccessType_ASIMD := .inl rfl
theorem simdData : AccessType.AccessType_ASIMD = .AccessType_GPR ∨
    AccessType.AccessType_ASIMD = .AccessType_ASIMD := .inr rfl

set_option maxRecDepth 100000 in
theorem witStoreAcc : StoreAcc (dacc .AccessType_GPR false) where
  gpr := .inl rfl
  write := rfl
  read := rfl
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
theorem witSimdAcc : StoreAcc (dacc .AccessType_ASIMD false) where
  gpr := .inr rfl
  write := rfl
  read := rfl
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem little (kind : AccessType) : runVal (BigEndian (dacc kind false).acctype) s0 = some false :=
  Mapped.dataBacked.littleEndian _

theorem littleR (kind : AccessType) : runVal (BigEndian (dacc kind true).acctype) s0 = some false :=
  Mapped.dataBacked.littleEndian _


end IsaWitness.Chip.GB10.S3StoreCallsSat

end
