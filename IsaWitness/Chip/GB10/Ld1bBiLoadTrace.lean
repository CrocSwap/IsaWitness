/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bLoadReads
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import all IsaWitness.Chip.GB10.Ld1bBiFinishFrame
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import all IsaWitness.Chip.GB10.SveBaseProfile
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public import IsaWitness.Chip.GB10.Ld1bWalkLevel
import IsaWitness.Chip.GB10.SveActiveBase
import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
import all IsaWitness.Chip.GB10.Ld1bBiSeedCut
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
public import IsaWitness.Chip.GB10.Ld1bAbortPost
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiExactQuery
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bBiInactiveRelease
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
public import IsaWitness.Chip.GB10.Ld1bBiGuardRelease
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.Ld1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

namespace Ld1bRegistry
open Sail.ConcurrencyInterfaceV1 IsaWitness.Std.LdstKit

private theorem read_walk (x : Fields) (s t z : State)
    (matched : MatchesChipFull gb10 s.regs)
    (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t)
    (ran : (finish x (lengthAt s.regs).toNat).run t = .ok () z) :
    let vl := (lengthAt s.regs).toNat
    let n := predicateSize vl
    let m := pValue (pg x) n s.regs
    ∃ (v : State) (base : BitVec 64) (seed : AccessDescriptor) (i : BitVec vl) (d : BitVec 8),
      v.regs = t.regs ∧ v.mem = s.mem ∧ v.events = t.events ∧
      (Mask.anyActive m 8 = true → base = Bytes.base x.rn s.regs) ∧
      (transfer x m i d (Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs)
        base).run v = .ok () z := by
  let vl := (lengthAt s.regs).toNat
  let n := predicateSize vl
  let m := pValue (pg x) n t.regs
  obtain ⟨u,b,i,d,seed,ur,um,ue,eq⟩ := seed_base x vl t m rfl
  let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed t.regs
  let k := transfer x m i d acc
  have mt : MatchesChipFull gb10 t.regs := by rw [tr]; exact matched
  obtain ⟨v,vr,vm,ve,bad⟩ := base_ok x.rn (Mask.anyActive m 8) (k b)
    (.peek (Bytes.base x.rn) k) u
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ mt) (eq.symm.trans ran)
  have rv := vr.trans ur
  have pm : pValue (pg x) n s.regs = m := by unfold m; rw [tr]; rfl
  have hd : Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs = acc := by
    rw [rv]
  have reg : Bytes.base x.rn v.regs = Bytes.base x.rn s.regs := by rw [rv,tr]; rfl
  change ∃ (v : State) (base : BitVec 64) (seed : AccessDescriptor) (i : BitVec vl) (d : BitVec 8),
      v.regs = t.regs ∧ v.mem = s.mem ∧ v.events = t.events ∧
      (Mask.anyActive (pValue (pg x) n s.regs) 8 = true → base = Bytes.base x.rn s.regs) ∧
      (transfer x (pValue (pg x) n s.regs) i d
        (Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs) base).run v = .ok () z
  rw [pm]
  split at bad
  · rw [Prog.run_peek] at bad
    refine ⟨v,Bytes.base x.rn v.regs,seed,i,d,rv,vm.trans (um.trans tm),ve.trans ue,fun _ => reg,?_⟩
    rw [hd]; exact bad
  · rename_i off
    refine ⟨v,b,seed,i,d,rv,vm.trans (um.trans tm),ve.trans ue,fun h => False.elim (off h),?_⟩
    rw [hd]; exact bad

end Ld1bRegistry

open Sail.ConcurrencyInterfaceV1

private theorem load_site {base : Nat} {w : BitVec 32} {s : State}
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)]) :
    (s.regs._PC.toNat - base,w,ld1bBiKey) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rw [a]
    · iterate 3 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 4 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 10 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 11 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..

/-- For each stage-one immediate byte load returning to EL0, recover the
ordered active reads, including the bytes assembled into the destination.
An inactive mask does not consult the base register. -/
theorem gb10_ld1bBi_load_trace {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ (drawn : __InstrEnc × BitVec 32) (sF sX t post : State) (x : Fields), ReachExec s sF sX drawn w ∧ encode x = w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      PMUEvent PMU_EVENT_INST_RETIRED t = .ok () post ∧ userEnd post = .ok () final ∧
      (∃ value, final.regs._Z = (SimdReg.updateZ (zt x) value sX.regs)._Z) ∧
      let vl := (lengthAt sX.regs).toNat
      let lanes := Ld1bRegistry.predicateSize vl
      let mask := pValue (pg x) lanes sX.regs
      ∃ (v : State) (ptr : BitVec 64) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
        v.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧ v.mem = sX.mem ∧
        (Mask.anyActive mask 8 = true → ptr = Bytes.base x.rn sX.regs) ∧
        let addr := address x.imm4.toInt lanes ptr
        let desc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs
        (load mask (zt x) lanes addr desc data init).run v = .ok () t ∧
        ∃ (u : State) (result : BitVec vl), Completed (fun i => Mem_read (addr i) 1 desc)
          ((List.range' 0 lanes).filter fun i => Mask.active mask 8 i) v u ∧ t.events = u.events ∧
          ((List.range' 0 lanes).foldlM (m := SailM) (fun a (i : Nat) =>
            if Mask.active mask 8 i then do
              let b ← Mem_read (addr i) 1 desc
              pure (Fill.put i b a)
            else pure (Fill.put i 0#8 a)) init) v = .ok result u ∧
          (Write.writeZ (zt x) result).run u = .ok () t ∧
          ∃ upper : Bool, final.regs._Z = (SimdReg.updateZ (zt x)
          (SimdReg.updatedZValue u.regs._Z[zt x] result vl upper) u.regs)._Z := by
  have h := load_site (s := s) (base := base) site
  obtain ⟨_,drawn,sF,sX,reach,_,t,post,hDec,pmu,done,_,_,_,vec,_⟩ :=
    gb10_sve_stage_one_frame H matched aligned view h ok user
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,enc⟩ := encode_onto q.word hit.2
  have word := enc.trans eq
  refine ⟨drawn,sF,sX,t,post,x,reach,word,hDec,pmu,done,?_⟩
  have mt := sve_fetch_match H reach matched
  have latch := inv.1.1.2.1.2
  rw [← word] at hDec
  obtain ⟨_,a,ar,am,ph,ranFinish⟩ := sve_memory_finish_ok ld1bBi (encode x) sX ready phase latch mt
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram access inv
    (fun _ => Ld1bRegistry.finish_taken x sX latch mt ram access inv) t hDec
  obtain ⟨v,ptr,seed,init,data,vr,vm,_,baseOk,loaded⟩ :=
    Ld1bRegistry.read_walk x sX a t mt ar am ph ranFinish
  unfold transfer at loaded
  refine ⟨?_,v,ptr,seed,init,data,vr.trans ar,vm,baseOk,loaded,?_⟩
  · have hv := vr.trans ar
    obtain ⟨back,prem,hI⟩ := sve_walk_frame ram access inv hv vm
      (Decode.cycleExecReady_sameRegs vr ph)
    have hq := sveByteReadQ_accSVEV2 v false true (x.rn.toNat != 31) seed
    have encV : ThisInstrA64 v.regs := by
      rw [hv]; exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
    have mtV : MatchesChipFull gb10 v.regs := by rw [hv]; exact mt
    let n := Ld1bRegistry.predicateSize (lengthAt sX.regs).toNat
    rcases ld1b_walk_profile (pValue (pg x) n sX.regs) (zt x) data init n (address x.imm4.toInt n ptr)
        witFp hI.1.1.1.1.user.aarch64 back prem hI hq encV mtV with
      ⟨_,value,good,regs,_⟩ | ⟨_,fault,_⟩
    · cases loaded.symm.trans good
      refine ⟨value,?_⟩
      rw [vec,regs,hv]; rfl
    · cases loaded.symm.trans fault
  obtain ⟨u,result,reads,events,fold,write,upper,regs⟩ := ld1b_load_reads _ _ _ _ _ _ _ _ _ loaded
  exact ⟨u,result,reads,events,fold,write,upper,vec.trans (congrArg (fun r => r._Z) regs)⟩

end IsaWitness.Chip.GB10
end
