/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischargeWalk
public import IsaWitness.Std.UserView.UserView.El0ReleaseQueries
public import IsaWitness.Chip.GB10.ReleaseReadBacking
public import IsaWitness.Std.Arch.Translate.Proof.RamRead
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.UserView.UserView.El0ReleaseQueries
import all IsaWitness.Chip.GB10.ReleaseDischargeWalk
import all IsaWitness.Std.Kit.Memory.Internal.Security
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Properties of the descriptor supplied by the selected operation. -/
structure ReleaseUserDescriptor (acc : AccessDescriptor) : Prop where
  level : acc.el = EL0
  security : acc.ss = .SS_NonSecure
  kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_IFETCH ∨ acc.acctype = .AccessType_ASIMD
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false

/-- The page-table bytes touched by this walk are present outside the model's device pages. -/
def ReleaseDescriptorBytes (s : State) (va : BitVec 64) (c : Cfg) (access : Access) : Prop :=
  ∀ a ∈ (translate c (memOf s) access va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧ (a + i) >>> 16 ≠ UART_BASE.toNat

private theorem userSecurity {s : State} (d : ReleaseStateDischarge s) : Mem.security0 s.regs = .SS_NonSecure := by
  obtain ⟨rme, el3, ns⟩ := ((cycleExecReady_iff s).1 d.execution).2
  simp [Mem.security0, rme, el3]
  exact ns

theorem gb10_release_inScope {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {v : ReleaseWalkValues} (d : ReleaseStateDischarge s) (sample : ReleasePeCensus s)
    (w : ReleaseWalkAt s va v) (a : ReleaseUserDescriptor acc)
    (bytes : ReleaseDescriptorBytes s va (v.config s) (accessOf acc true)) :
    InScope s va acc (v.config s) := by
  have u := d.step.user
  have ns := ((cycleExecReady_iff s).1 d.execution).2
  obtain ⟨t, cur, _⟩ := gb10_currentSecurity_el0_nonSecure s u ns
  exact { cfg := gb10_release_cfgAt d sample w
          el0 := a.level, nonsecure := a.security, kind := a.kind, plain := a.plain
          s1on := gb10_vhe_s1_enabled d.vhe acc.acctype
          execEL0 := u.el0, aarch64 := u.aarch64, aa64el0 := u.aa64el0, noA32 := u.noAArch32Above
          curSS := by simp only [runVal, cur, a.security]
          noSPE := d.step.off.speIdle
          debugQuiet := el0_scope_debug u d.step.off d.hardware.noRme (userSecurity d)
          descMem := bytes }

theorem gb10_release_prefetch {s : State} {v : ReleaseWalkValues}
    (d : ReleaseStateDischarge s) (sample : ReleasePeCensus s) (w : ReleaseWalkAt s s.regs._PC v)
    (bytes : ReleaseDescriptorBytes s s.regs._PC (v.config s) fetchAccess)
    (legal : s.regs.PSTATE.IL = 0#1) (aligned : s.regs._PC.toNat % 4 = 0)
    (ss : s.regs.PSTATE.SS = 0#1) : CyclePreFetchReady s := by
  obtain ⟨acc, selected, el, ns, kind, access, plain⟩ := el0_fetch_descriptor d.step.user (userSecurity d)
  refine (cyclePreFetchReady_iff s).2 ⟨d.step, ⟨?_, d.step.off.mdscr.1, acc, v.config s, selected, ?_⟩⟩
  · exact ⟨d.step.user.el0, d.step.user.aarch64, legal, aligned, ss⟩
  · exact gb10_release_inScope d sample w ⟨el, ns, .inr (.inl kind), plain⟩ (access.symm ▸ bytes)

/-- Positive-width reads at an admitted RAM span avoid both device windows and return
the model's normal status at this physical read. -/
theorem gb10_release_physical_read {s : State} {n : Nat} {desc : AddressDescriptor}
    (acc : AccessDescriptor) (ti : Option TranslationInfo) (positive : 0 < n)
    (backed : ReleaseRamReadBacking gb10 s n desc.paddress.address.toNat) :
    (∀ i < n, isMMIO (desc.paddress.address.toNat + i) = false) ∧
      ∃ value finish, PhysMemRead desc n acc ti s = .ok (CreatePhysMemRetStatus Fault.Fault_None, value) finish := by
  obtain ⟨located, bytes⟩ := (releaseRamReadBacking_iff _ _ _ _).1 backed
  have win := (outsideModelWindows_iff _).2 (ramAvoidsModelWindows _ (by simpa using located 0 positive))
  have gic := win.1
  have uart := win.2
  obtain ⟨value, read⟩ := physMemReadBacked n desc acc ti s
    (by simpa only [Nat.shiftRight_eq_div_pow, Nat.reducePow] using gic)
    (by simpa only [Nat.shiftRight_eq_div_pow, Nat.reducePow] using uart) bytes
  exact ⟨(ordinaryRamSpan positive located).1, value, _, read⟩

end IsaWitness.Chip.GB10
end
