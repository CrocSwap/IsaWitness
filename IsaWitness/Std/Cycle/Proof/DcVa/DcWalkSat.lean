module
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcS1
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.AddImm
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
private noncomputable def cvac : AccessDescriptor :=
  { witMappedAcc with acctype := .AccessType_DC, cacheop := .CacheOp_Clean, cachetype := .CacheType_Data, opscope := .CacheOpScope_PoC, read := false, write := false }
private noncomputable def cvacF : FaultRecord :=
  { (default : FaultRecord) with statuscode := .Fault_None, access := cvac }

private theorem walk_of_scope {s : State} {c : IsaWitness.Std.Translate.Cfg} {acc : AccessDescriptor} {va : BitVec 64}
    (I : DcScope s va acc c) (f : FaultRecord) (hf : f.statuscode = .Fault_None)
    (pre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (reads : (translate c (memOf s) (accessOf acc true) va).reads = [0, 0x2000]) :
    ∃ wp r t evs, AArch64_S1Walk f wp va c.regime acc 64 s = .ok r t ∧
      FrameEv s t evs ∧ ReadsLog [0, 0x2000] evs := by
  obtain ⟨w, F⟩ := cfgAt_facts I.cfg
  have zero := F.zero
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
  have disch0 := (disch_ok _ F.v1 va).runVal F.wpRun zero.1
  have H : L4Hyp s s va c w w :=
    ⟨F, rfl, rfl, disch0, I.execEL0, I.aarch64, I.aa64el0, I.noA32⟩
  have p := pre
  simp only [Bool.or_eq_false_iff] at p
  obtain ⟨r,t,hr,evs,he,hl,_⟩ := s1walk_runs_cache c w c.regime acc va s s (envOf H) permRel
    (fun p tp d p' h hp => permRel_step p p' tp d h hp)
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure ⟨_, p.1.2⟩)
    rfl I.nonsecure p.1.1 (startLevel_le _) f hf (walk_present_of_descMem I.descMem pre s rfl)
  refine ⟨w,r,t,evs,hr,he,?_⟩
  unfold translate at reads
  rw [pre] at reads
  simp only [Bool.false_eq_true, ite_false] at reads
  split at reads <;> rw [← reads] <;> exact hl

/-- A mapped data-cache walk with both table descriptors present. -/
public theorem dcWalk_sat :
    ∃ (s : State) (c : IsaWitness.Std.Translate.Cfg) (acc : AccessDescriptor) (f : FaultRecord),
      DcScope s 0x4000#64 acc c ∧ acc.acctype = .AccessType_DC ∧
      f.access = acc ∧ f.statuscode = .Fault_None ∧
      ∃ wp r t evs, AArch64_S1Walk f wp 0x4000#64 c.regime acc 64 s = .ok r t ∧
        FrameEv s t evs ∧ ReadsLog [0, 0x2000] evs := by
  have I := witMapped_inScope
  have pre : (witMappedCfg.epd || witMappedCfg.vaOutOfRange (accessOf cvac true) 0x4000#64 ||
      witMappedCfg.e0pd) = false := by decide +kernel
  have reads : (translate witMappedCfg (memOf (witState witMemMapped)) (accessOf cvac true) 0x4000#64).reads =
      [0, 0x2000] := by rw [memOf_witMapped]; decide +kernel
  have D : DcScope (witState witMemMapped) 0x4000#64 cvac witMappedCfg :=
    ⟨I.cfg,I.el0,I.nonsecure,⟨rfl,.inl ⟨rfl,rfl⟩⟩,I.plain,by decide +kernel,I.execEL0,
      I.aarch64,I.aa64el0,I.noA32,I.curSS,I.noSPE,I.debugQuiet,
      fun a ha => I.descMem a (by rw [witMappedReads]; rwa [reads] at ha)⟩
  exact ⟨_,_,_,cvacF,D,rfl,rfl,rfl,walk_of_scope D cvacF rfl pre reads⟩
end IsaWitness.Std.Cycle.Proof
