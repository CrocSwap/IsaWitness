/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFlagsFrame
import all IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Std.Kit.SimdReg.Defs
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

open Sail.ConcurrencyInterfaceV1

/-- Successful LD1B BI preserves all four flags for any input predicate. -/
theorem gb10_ld1bBi_keeps_flags {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  have h := load_site (s := s) (base := base) site
  obtain ⟨_,drawn,sF,sX,reach,_,t,post,hDec,pmu,done,_,pre,last⟩ :=
    gb10_sve_stage_one_flags H matched aligned view h ok user
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,enc⟩ := encode_onto q.word hit.2
  have word := enc.trans eq
  have mt := sve_fetch_match H reach matched
  have latch := inv.1.1.2.1.2
  rw [← word] at hDec
  obtain ⟨_,a,ar,am,ph,ranFinish⟩ := sve_memory_finish_ok ld1bBi (encode x) sX ready phase latch mt
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram access inv
    (fun _ => Ld1bRegistry.finish_taken x sX latch mt ram access inv) t hDec
  obtain ⟨v,ptr,seed,init,data,vr,vm,_,baseOk,loaded⟩ :=
    Ld1bRegistry.read_walk x sX a t mt ar am ph ranFinish
  unfold transfer at loaded
  have hv := vr.trans ar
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
    obtain ⟨hn,hz,hc,hvFlag⟩ := last
    rw [regs,hv] at hn hz hc hvFlag
    exact ⟨hn.trans pre.1,hz.trans pre.2.1,hc.trans pre.2.2.1,hvFlag.trans pre.2.2.2⟩
  · cases loaded.symm.trans fault

end IsaWitness.Chip.GB10
end
