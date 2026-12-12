module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
public import IsaWitness.Std.Cycle.Proof.TypedBytesCall
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.Std.Cycle.Proof.S3TypedPath
public import IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
open IsaWitness.Std.Leak

private theorem wbHost : runVal (TranslationRegime EL0) s1 = some .Regime_EL20 := by
  have eq20 {o : Option Regime}
      (h : (match o with | some .Regime_EL20 => true | _ => false) = true) :
      o = some .Regime_EL20 := by
    split at h <;> first | rfl | cases h
  exact eq20 (by decide +kernel)

/-- Actual eight-byte store and its trace on the writable GB10 page. -/
public theorem typed_write_events_sat :
    ∃ (s t : State) (acc : AccessDescriptor),
      WBMap s ∧ ExecInvW [] s s ∧
      (Mem.Call.writePO 0#64 8 acc false false 0).run s = .ok () t ∧
      ExecInvW [] s t ∧ EventsPrefix s t ∧
      ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(true, 0#64, 8)] := by
  have width : SizeOK 8 := by unfold SizeOK; decide
  have q : inQuantity16 0#64 8 := inQuantity16_of (by decide) (by decide)
  have data : DataStoreAcc dacc :=
    ⟨.inl rfl,rfl,rfl,d_splain.1,d_splain.2.1,d_splain.2.2.2.2.2⟩
  have little := of_decide_eq_true (List.all_eq_true.mp MappedRW.little0 dacc.acctype
    (MappedRW.mem_accTypes dacc.acctype))
  obtain ⟨_, t, ok, _⟩ := memSet2_aligned_run (n := 8) false 0 scope store
    MappedRW.memPremises width (by decide) q little (hall true 8 (by decide)) rfl
  obtain ⟨post, p, e⟩ := write2_bytes witFp rfl MappedRW.dataBacked MappedRW.memPremises
    wbHost mappedWB d_el0 ⟨data.data, scope.nonsecure, d_plain⟩ data 0#64 8 false 0
    width (by simp) (fun _ => by decide) s1 () t s1_inv ok
  exact ⟨s1,t,dacc,mappedWB,s1_inv,ok,post,p,
    fun b => (e b).trans (Rel2.accBytes_one true 0#64 8 b).symm⟩

end IsaWitness.Chip.GB10.S3StoreOkSat
