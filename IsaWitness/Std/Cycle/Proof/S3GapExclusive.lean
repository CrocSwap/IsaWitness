module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0

/-! # Gap 7 (`memExclusiveArgs`) at `PartTakenQ`

`setExclusive` / `exclusivePass` call arguments from `PartTakenQ` (size ∈ {1,2,4,8,16}), `ExecInvW`,
`DataMemoryBacked sX` and `MemPremises sX`. For `setExclusive` the monitor write stays in the invariant because
`__ExclusiveMonitorSet ∈ W` (`s3_partTaken_of_gaps` supplies it from the form's call footprint). The exclusive access
descriptor is EL0, Non-secure, GPR and plain; it is not transactional because `FEAT_TME = false`
(`CycleSynchronousEntryConfig`, part of `ExecFrame`). -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem monitorAccess_facts {W : Footprint} {sX s : IsaWitness.Std.State} (hI : ExecInvW W sX s)
    (op : MemOp) :
    (monitorAccess op s).el = EL0 ∧ (monitorAccess op s).ss = SecurityState.SS_NonSecure ∧
    ((monitorAccess op s).acctype = AccessType.AccessType_GPR ∨
      (monitorAccess op s).acctype = AccessType.AccessType_ASIMD) ∧
    ((monitorAccess op s).transactional = false ∧ (monitorAccess op s).nonfault = false ∧
      (monitorAccess op s).firstfault = false ∧ (monitorAccess op s).ls64 = false ∧
      (monitorAccess op s).tagaccess = false ∧ (monitorAccess op s).a32lsmd = false) ∧
    SecurityEncodingValid s.regs := by
  have hW : ExecW sX s := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have hR := (cycleExecReady_iff s).1 (execW_iff.1 hW).1
  have hTme : featureAt s.regs .FEAT_TME = false := (execW_iff.1 hW).2.1.1.2.1
  have hNonSec := hR.2
  refine ⟨hR.1.user.el0, ?_, Or.inl rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, hR.1.user.securityEncoding⟩
  · show security0 s.regs = _
    unfold security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  · show tmeFlag s.regs = false
    simp [tmeFlag, hTme]

private theorem size_nat {sz : Int} (h : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16) :
    ∃ n : Nat, sz = (n : Int) ∧ n ≤ 16 := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, rfl, by decide⟩
  · exact ⟨2, rfl, by decide⟩
  · exact ⟨4, rfl, by decide⟩
  · exact ⟨8, rfl, by decide⟩
  · exact ⟨16, rfl, by decide⟩

theorem memExclusiveArgs_gap {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size : Int) :
    W.Pairwise Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX → ExecInvW W sX u →
    (Loc.bBool .__ExclusiveMonitorSet ∈ W → PartTakenQ u (.mem (.setExclusive va size)) →
      MemSetExclusivePremise W u va size) ∧
    (PartTakenQ u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size) := by
  intro hWd hB hM hI
  constructor
  · intro hMon hq
    have hI1 := execInvW_setExclusiveMonitor hWd hMon hI
    obtain ⟨n, hsz, hle⟩ := size_nat (sz := size) hq
    obtain ⟨hEl, hSs, hK, hP, hSec⟩ := monitorAccess_facts hI1 .MemOp_LOAD
    obtain ⟨c, hSc⟩ := inScope_of_execInvW hB hI1 va _ hEl hSs hK hP
    exact ⟨hMon, n, c, hsz, hle, hSc, memPremises_of_execInvW hB hI1 hM, hSec⟩
  · intro hq
    obtain ⟨n, hsz, hle⟩ := size_nat (sz := size) hq
    obtain ⟨hEl, hSs, hK, hP, hSec⟩ := monitorAccess_facts hI .MemOp_STORE
    obtain ⟨c, hSc⟩ := inScope_of_execInvW hB hI va _ hEl hSs hK hP
    exact ⟨n, c, hsz, hle, hSc, memPremises_of_execInvW hB hI hM, hSec⟩

end

end IsaWitness.Std.Cycle.Proof
