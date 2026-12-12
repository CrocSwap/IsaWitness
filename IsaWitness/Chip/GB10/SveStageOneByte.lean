/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordBytes
import all IsaWitness.Chip.GB10.SveWordTranslation
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Chip.GB10.DcMappedSat
import all IsaWitness.Chip.GB10.SveWordRam
import all IsaWitness.Chip.GB10.SveWordCheck
import all IsaWitness.Chip.GB10.SveWordStart
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Chip.GB10.DcMappedStart
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Chip.GB10.CntbRegistryInv
import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

public import IsaWitness.Chip.GB10.SveStageOneData
public import IsaWitness.Chip.GB10.SveWordWitness
import all IsaWitness.Chip.GB10.SveWordWitness
import all IsaWitness.Chip.GB10.SveWordReceipt
import all IsaWitness.Chip.GB10.SveWordQuiet
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
open SveWordExample IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Kit.Closure.WKeep (W)

private theorem byte_map (w : BitVec 32) (a : Access)
    (ha : a = Mem.Store.readAccess ∨ a = wrAccess) :
    okResult (translate wCfg (memOf (st w)) a 0#64) = some (0x20000, none) := by
  let ref := translate wCfg (fun x => (lookupList (SveFetchExample.descs false) x).getD 0) a 0#64
  have bounds : ref.reads.all (fun x => decide (x < 0x4000)) = true := by
    unfold ref
    rcases ha with rfl | rfl <;> decide +kernel
  have eq : translate wCfg (memOf (st w)) a 0#64 = ref := by
    rw [SveWordExample.memOf_st]
    apply readSetLocal
    intro x hx i hi
    have h : x < 0x4000 := of_decide_eq_true (List.all_eq_true.mp bounds x hx)
    exact congrArg (fun v : Option (BitVec 8) => v.getD 0) (below w (x + i) (by omega)).symm
  rw [eq]
  have h : (match okResult ref with
    | some (pa, none) => pa == 0x20000 | _ => false) = true := by
    unfold ref
    rcases ha with rfl | rfl <;> decide +kernel
  generalize okResult ref = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20000) = true at h
      rw [beq_iff_eq.mp h]

private theorem cfg_see {s u : State} {see : Int} (hr : u.regs = Register.SEE.set see s.regs) :
    cfgAt u 0#64 = cfgAt s 0#64 := by
  have f : Footprint.Frames [.bInt .SEE] (Register.SEE.set see) := by
    intro r
    simp only [Footprint.restore,List.foldl,Loc.copy,Register.SEE,Regs.ref_Int]
    congr 1
    funext k
    by_cases h : k = .SEE <;> simp [h]
  have ag {ls : List Loc} (d : ∀ k ∈ ls, ∀ l ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap k l = false) :
      Agree ls s.regs u.regs := by
    rw [hr]
    exact fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged f (d k hk) s.regs)
  exact ArchFacts.cfgAtControlLocal _ _ _ (ag (by decide +kernel))

public theorem sve_stage_one_byte (w : BitVec 32)
    (hw : w ∈ [0xa400a020#32,0xe400e000]) :
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs = Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs ∧
      sX.regs.gpr = s.regs.gpr ∧ sX.regs._P = s.regs._P ∧ sX.regs._Z = s.regs._Z ∧
      ∀ (u : State) (see : Int), u.regs = Register.SEE.set see sX.regs → u.mem = sX.mem →
        cfgAt u 0#64 = some c ∧
        okResult (translate c (memOf u) Mem.Store.readAccess 0#64) = some (0x20000, none) ∧
        okResult (translate c (memOf u)
          {fetch := false, read := false, write := true, aligned := true} 0#64) = some (0x20000, none) := by
  have validW := sve_word_valid w (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> decide +kernel)
  obtain ⟨sF,sX,drawn,reach⟩ := receipt w validW
  have result0 : okResult (translate wCfg (memOf (st w)) fetchAccess 0#64) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok w
    obtain ⟨a', _, _, ha', _, hfa', _, _⟩ := ifetchAcc_run acc_eq
    rw [ha'] at hfa'
    rw [← hfa']
    unfold okResult
    rw [heq]
  obtain ⟨mem,cfg,g,p,z⟩ := sve_stage_one_data (hyp w) reach
    (by rw [aligned]; rfl) (fetch_view w) (pa := 0x20000) (by rw [aligned]; exact result0)
  refine ⟨st w,sF,sX,wCfg,wAcc,drawn,hyp w,premises w,(vheWitnessMatches (-1)).full,
    fetch_view w,reach,rfl,g,p,z,?_⟩
  intro u see hr hm
  have phys : memOf u = memOf (st w) := by unfold memOf; rw [hm,mem]
  rw [cfg_see hr,cfg,phys]
  exact ⟨cfg0 w,byte_map w _ (.inl rfl),byte_map w _ (.inr rfl)⟩

end IsaWitness.Chip.GB10
