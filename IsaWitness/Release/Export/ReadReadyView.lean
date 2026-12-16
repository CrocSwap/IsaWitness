/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ReadFlat

/-!
# `Release.Export.ReadReadyView`: the statement of `readReady_of_view` (M1b B1b-2)

`ReadReady s va acc n pair` (the premise of the flat-read contract `flatRead`) from view-level and
configuration facts, every one a function of `(s.regs, s.mem)` only:

* `AccScope acc`: the descriptor is an EL0, Non-secure, plain GPR/SIMD data access;
* `MachineScope s acc`: the state part of `InScope` (EL0 in AArch64, no AArch32 above, no SPE,
  debug quiet, stage 1 enabled for every configuration, current security state is `acc.ss`);
* `ReadDescDisjoint s`: no EL0-readable physical byte lies in a walked descriptor (the
  page-table invariant every L6 read/store export already takes);
* `DataMemoryBacked s`, `MemPremises s`, `DataLoadAcc acc`;
* the bytes are EL0-readable: `∀ i < n, (el0ReadByte? s (va + i)).isSome`;
* an unaligned access also needs `UnalignedReadOk` per byte: the EL0 unaligned data read
  translates (Normal memory; an unaligned access to a Device page takes an alignment fault, so
  `readPlan` fails there although `el0ReadByte?`, an aligned translation, succeeds);
* size, pair size, ordered ⇒ aligned, and `va.toNat + n ≤ 2 ^ 55` (no wrap, and every byte in
  the lower VA range, so one configuration covers all of them).

`ReadReadyOfView` is the theorem's statement as a `Prop`, so a consumer can take it as a named
hypothesis before the proof lands.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.L6.L3A (ReadDescDisjoint)
set_option autoImplicit false

/-- The descriptor part of `InScope`: an EL0, Non-secure, plain GPR/SIMD data access. -/
structure AccScope (acc : AccessDescriptor) : Prop where
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false

/-- The state part of `InScope` (every field but `cfg`, `descMem` and the descriptor fields), with
stage 1 enabled for every configuration the state assigns. -/
structure MachineScope (s : State) (acc : AccessDescriptor) : Prop where
  s1on : ∀ (va : BitVec 64) (c : Translate.Cfg), cfgAt s va = some c →
    runVal (ArmFull.Functions.AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (ArmFull.Functions.CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (ArmFull.Functions.AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨
        ArmFull.Functions._get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) s = some false

/-- The EL0 unaligned data read of `x` translates (true on Normal memory; an unaligned Device
access takes an alignment fault, `Release.L6.L5C.deviceAlignment_alts`). -/
def UnalignedReadOk (s : State) (x : BitVec 64) : Prop :=
  ∀ c : Translate.Cfg, cfgAt s x = some c →
    (okResult (translate c (memOf s) ⟨false, true, false, false⟩ x)).isSome

/-- **The statement of `readReady_of_view`.** -/
def ReadReadyOfView : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool),
    DataMemoryBacked s → MemPremises s → ReadDescDisjoint s →
    DataLoadAcc acc → AccScope acc → MachineScope s acc →
    (∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) →
    (isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (pair = true → n = 8 ∨ n = 16) →
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    va.toNat + n ≤ 2 ^ 55 →
    Leak.ReadReady s va acc n pair

/-- The EL0 GPR load descriptor is a data load, whatever descriptor `D` the model draws. -/
theorem dataLoadAcc_accGPR0 (D : AccessDescriptor) (r : Regs) :
    DataLoadAcc (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The EL0 GPR load descriptor is in scope, whatever descriptor `D` the model draws, when the EL0
security state is Non-secure and no transaction is open (both functions of the registers). -/
theorem accScope_accGPR0 (D : AccessDescriptor) (r : Regs)
    (hss : Mem.security0 r = SecurityState.SS_NonSecure) (htme : Mem.tmeFlag r = false) :
    AccScope (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨rfl, hss, Or.inl rfl, htme, rfl, rfl, rfl, rfl, rfl⟩

end IsaWitness.Release.Export.ReadReadyView
