module
public import IsaWitness.Std.Cycle.Proof.S3TypedPath
public import IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
import all IsaWitness.Std.Cycle.Proof.S3GapExclusive
import all IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor
import all IsaWitness.Std.Arch.Memory.Defs.ExclusiveMonitor
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 4096
public section

private theorem aligned_check {s : State} {op : MemOp} {c : Translate.Cfg}
    (hs : InScope s 0#64 (monitorAccess op s) c) (sec : SecurityEncodingValid s.regs)
    {α : Type} (next : AddressDescriptor → SailM α)
    (cont : ∀ ad u, (∃ alt ∈ (translate c (memOf s) (accessOf (monitorAccess op s) true) 0#64).alts,
      Agrees u 0#64 (monitorAccess op s) c alt.outcome ad) → ∀ z, ∃ v t, next ad z = .ok v t) :
    ∃ v t, addressCheck op 0#64 8 next s = .ok v t := by
  have mk := createAccDescExLDST_run op false false s hs.execEL0 hs.noA32 hs.aa64el0 sec hs.aarch64
  let cut := skipState (accSites s.regs) (bumpState 769 s)
  have fr : Frame s cut := (Store.frame_bump 769 s).trans (frame_skip _ _)
  have sc := inScope_same_regs_mem hs fr.1 fr.2.1
  obtain ⟨ad,z,ht,alt,ha,_,agree,_⟩ := translateAddress sc (.inl rfl) true 8
  have hm : memOf cut = memOf s := by unfold memOf; rw [fr.2.1]
  rw [hm] at ha
  obtain ⟨v,t,h⟩ := cont ad cut ⟨alt,ha,agree⟩ z
  refine ⟨v,t,?_⟩
  have al : IsAligned__1 0#64 8 = true := by decide +kernel
  unfold addressCheck
  rw [bind_okS mk]
  simp only [al,Bool.not_true,Bool.false_eq_true,ite_false]
  change (AArch64_TranslateAddress 0#64 (monitorAccess op s) true 8 >>= next) cut = _
  rw [bind_okS ht]
  exact h

theorem typed_pass_path_sat :
    ∃ (s t : State) (b : Bool), WriteFpOK [] ∧ s.regs.PSTATE.nRW = 0#1 ∧
      DataMemoryBacked s ∧ MemPremises s ∧ ExecInvW [] s s ∧
      AArch64_ExclusiveMonitorsPass 0#64 8 s = .ok b t ∧
      Path [] s t ∧ ExecInvW [] s t ∧ Leak.EventsPrefix s t ∧ t.tags = s.tags := by
  obtain ⟨el,ss,k,p,sec⟩ := monitorAccess_facts s1_inv .MemOp_STORE
  obtain ⟨c,sc⟩ := inScope_of_execInvW MappedRW.dataBacked s1_inv 0#64 _ el ss k p
  have cfg := sc.cfg
  rw [MappedRW.cfg_eq] at cfg
  cases cfg
  have ok : ∃ b t, AArch64_ExclusiveMonitorsPass 0#64 8 s1 = .ok b t := by
    rw [exclusiveMonitorsPass_run,passMonitor]
    apply aligned_check sc sec
    intro ad u hx z
    obtain ⟨alt,ha,hag⟩ := hx
    have eq : accessOf (monitorAccess .MemOp_STORE s1) true = accessOf dacc true := rfl
    rw [eq] at ha
    obtain ⟨attrs,ng,gp,ho⟩ := okAlt ha
    rw [ho] at hag
    have hn : ad.fault.statuscode = Fault.Fault_None := hag.2.1
    have hf : IsFault ad = false := by simp only [IsFault,hn]; rfl
    simp only [hf,Bool.false_eq_true,ite_false,passAt_run]
    split <;> exact ⟨_,_,rfl⟩
  obtain ⟨b,t,hr⟩ := ok
  have w : Leak.SizeOK 8 := .inr (.inr (.inr (.inl rfl)))
  exact ⟨s1,t,b,witFp,rfl,MappedRW.dataBacked,MappedRW.memPremises,s1_inv,hr,
    .exclusivePass w hr, exclusivePass_exec witFp rfl MappedRW.dataBacked MappedRW.memPremises s1_inv w hr⟩

end
end IsaWitness.Chip.GB10.S3StoreOkSat
