module
import all IsaWitness.Chip.GB10.TypedWriteEventsSat
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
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
namespace IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
open IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
open IsaWitness.Std.Leak


/-- Actual eight-byte read and its trace on the same GB10 page as the store. -/
public theorem typed_read_events_sat :
    ∃ (s t : State) (acc : AccessDescriptor) (v : BitVec 64),
      WBMap s ∧ ExecInvW [] s s ∧
      (Mem.Call.read 0#64 8 acc).run s = .ok v t ∧
      ExecInvW [] s t ∧ EventsPrefix s t ∧
      ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(false, 0#64, 8)] := by
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hq := q0 8 hw
  have sc := scope .AccessType_GPR false false (.inl rfl)
  have hd := rdData .AccessType_GPR false (.inl rfl)
  have hl := rdLittle .AccessType_GPR false false (.inl rfl)
  have back := backedSome .AccessType_GPR false false (IsAligned__1 0#64 8) (.inl rfl) 8 (by decide)
  have notOrd : ((rd .AccessType_GPR false false).acqsc || (rd .AccessType_GPR false false).acqpc ||
      (rd .AccessType_GPR false false).relsc) = false := by decide +kernel
  have noH : ((rd .AccessType_GPR false false).acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ready : ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd .AccessType_GPR false false)
      (IsAligned__1 0#64 (8 : Nat))) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ∀ i < 8, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
    intro alt h
    obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR false false (.inl rfl) h
    exact ⟨0x20000, a, g, p, ho, back alt h _ _ _ _ ho⟩
  obtain ⟨value, final, completed, _⟩ := memRead2_quantitySingle_run false sc hd MappedRW.memPremises hw hq noH hl
    (fun o => by rw [notOrd] at o; cases o) ready

  have hrun : Mem_read 0#64 8 (rd .AccessType_GPR false false) s1 = .ok value final := by
    unfold Mem_read
    simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
      PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  obtain ⟨post, p, e⟩ := read2_bytes witFp rfl MappedRW.dataBacked MappedRW.memPremises
    wbHost mappedWB sc.el0 ⟨hd.data, sc.nonsecure, sc.plain⟩ hd 0#64 8 false
    hw (by simp) (fun _ => by decide) s1 value final s1_inv completed
  exact ⟨s1,final,rd .AccessType_GPR false false,value,mappedWB,s1_inv,hrun,post,p,
    fun b => (e b).trans (Rel2.accBytes_one false 0#64 8 b).symm⟩

end IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
