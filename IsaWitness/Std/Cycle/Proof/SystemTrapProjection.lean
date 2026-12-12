module
public import IsaWitness.Std.Cycle.Proof.BtiEntryProjection
import IsaWitness.Std.Cycle.Proof.S3SysTrap128
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Arch.Exception.Defs.Svc
import all IsaWitness.Std.Arch.Exception.Defs.Drive
import all IsaWitness.Std.Model.Regime
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 800000

public theorem faultingPC_projection {s before t : State} {el : BitVec 2} {rec : ExceptionRecord}
    (ready : CycleExecReady s) (sync : CycleSynchronousEntryConfig s.regs)
    (same : Drive.Same s before) (lvl : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (avail : haveEL s.regs el = true) (on2 : el = EL2 → (el2Enabled s).1 = true)
    (tr : AArch64_TakeException el rec s.regs._PC 0 before = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    projRegs t = projRegs s ∧ CycleEpilogueReady t ∧
    ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have nz : el ≠ EL0 := by rcases lvl with rfl | rfl | rfl <;> decide
  have ctx := exceptionEntry_ctx_of_available s before same ready.1.user (haltedAt_of_off ready.1.off)
    sync.1.2.2.2.2.1 sync.2.1 el nz avail on2
  have quiet := catchQuiet_of_off s before ready.1.off same
  have obs := ((Iesb.takeException_observed el rec s.regs._PC 0 before ctx quiet).2 _ t tr).2
  have ep := entry_epilogue_of_exec_at (cycleExecReady_of_same ready same) obs lvl (fun h2 => by
    have en := (el2Enabled_congr s before same.1 ready.1.user.noAArch32Above.2.2).trans (on2 h2)
    exact ⟨(el2Enabled before).2, by rw [el2Enabled_run, en]⟩)
  have low := vlow_of_entry (s := s) ctx quiet tr (fun i => by rw [same.1])
  rw [← show before.regs._PC = s.regs._PC by rw [same.1]] at obs
  obtain ⟨ht, saved, eq⟩ := trapReceipt_projection (cycleExecReady_of_same ready same) lvl obs
    (vlow_of_entry (s := before) ctx quiet tr (fun _ => rfl))
  rw [same.1] at saved
  have proj := eq.trans (projRegs_congr same.1)
  exact ⟨ht, saved, low, proj, ep, fun u post =>
    (projRegs_of_syncEnd post ep (by rw [ht]; exact nz)).trans proj⟩

public theorem systemTrap_projection {x s t : State} {el : BitVec 2} {ec : Int}
    (h : ExecW x s) (lvl : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (avail : haveEL s.regs el = true) (on2 : el = EL2 → (el2Enabled s).1 = true)
    (supported : ec = 20 ∨ ec = 0 ∨ ec = 7 ∨ ec = 24)
    (tr : AArch64_SystemAccessTrap el ec s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    projRegs t = projRegs s ∧ CycleEpilogueReady t ∧
    ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have nz : el ≠ EL0 := by rcases lvl with rfl | rfl | rfl <;> decide
  have user := h.1.1.user
  rcases supported with rfl | base
  · obtain ⟨_, _, ⟨_, _, _, rfl⟩, same, route⟩ := systemTrap128_handoff el s user.el0 nz avail
    exact faultingPC_projection h.1 h.2.1.1 same lvl avail on2 (route.symm.trans tr)
  · obtain ⟨_, _, ⟨_, _, _, rfl⟩, same, route⟩ :=
      systemTrapClasses_handoff el ec s user.el0 nz avail user.aarch64 user.aa64el0 base
    exact faultingPC_projection h.1 h.2.1.1 same lvl avail on2 (route.symm.trans tr)

end IsaWitness.Std.Cycle.Proof
