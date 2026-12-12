module
public import IsaWitness.Std.Cycle.Proof.DcWalkBacked
public import IsaWitness.Std.Cycle.Proof.ZeroControls
public import IsaWitness.Std.Arch.Fetch.DcScopeTransport
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultWalkV3
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- Aligned DC, IC and DC ZVA translation, including the fault case and any
pre-translation choices that preserve the caller's registers and memory. -/
public theorem cache_quiet_walk {W : Footprint} {sX s x u : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {size : Int} {ad : AddressDescriptor}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (scope : DcScope s va acc c) (hr : x.regs = s.regs) (hm : x.mem = s.mem)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u) :
    EventsPrefix x u ∧ NoSveData x u ∧ dataVATraceV3 (eventDelta x u) = [] ∧
    u.regs = s.regs ∧ (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) := by
  obtain ⟨tlb, rme, reg, mde, hde, _⟩ := zero_controls gap inv host
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := gap.reach
  have ram := (reachExec_execInv H reach).2.1
  have sc := scope.same_regs_mem hr hm
  have rx := (cfgAt_facts sc.cfg).choose_spec.regime.trans
    ((cfgAt_facts scope.cfg).choose_spec.regime.symm.trans reg)
  obtain ⟨pref, ev⟩ := translateAddress_walkEventV3 va acc true size scope.el0 x u ad
    (by rw [hr]; exact tlb) (by rw [hr]; exact rme) rx
    (by rw [hr]; exact mde) (by rw [hr]; exact hde) tr
  obtain ⟨_, _, eqn, o, up, es, agree, frame, evidence, log, fields⟩ :=
    translateAddress_cache_log sc size
  rw [tr] at eqn
  cases eqn
  have nil : dataVATraceV3 (eventDelta x u) = [] := by
    apply quiet ev
    rw [eventDelta_of_append frame.2.2.1]
    rw [show memOf x = memOf s by unfold memOf; rw [hm]] at log
    rintro _ h pa n v k tag rfl
    have hb := cache_walk_backed ram inv scope log h 0 (by decide)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1
  refine ⟨pref, noSveData_of_traceNilV3 nil, nil, frame.1.trans hr, ?_⟩
  intro fault
  cases o with
  | ok pa attrs ng gp =>
    simp only [Agrees] at agree
    simp only [IsFault, agree.2.1] at fault
    cases fault
  | fault kind level =>
    simp only [Agrees] at agree
    obtain ⟨stage, gpc⟩ := fields kind level rfl
    have bound := evidence.2.2 kind level rfl
    refine ⟨⟨?_, ?_, ?_, stage, gpc, ?_⟩, agree.2.2.2⟩
    · rw [agree.2.1]
      cases kind <;> simp [FaultKind.code]
    · rw [agree.2.2.1]; omega
    · rw [agree.2.2.1]; omega
    · rw [agree.2.2.2]
      exact scope.plain.2.2.2.1

end IsaWitness.Std.Leak
