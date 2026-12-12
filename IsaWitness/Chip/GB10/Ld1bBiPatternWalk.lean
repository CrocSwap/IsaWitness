/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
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
theorem gb10_ld1bBi_pattern_walk {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∃ x : Fields, encode x = q.word ∧
      (∃ value, z.regs._Z = (SimdReg.updateZ (zt x) value s.regs)._Z) ∧
      let vl := (lengthAt s.regs).toNat
      let lanes := Ld1bRegistry.predicateSize vl
      let mask := pValue (pg x) lanes s.regs
      ∃ (v : State) (ptr : BitVec 64) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
        v.regs = Register.SEE.set ld1bBi.seeIndex s.regs ∧ v.mem = s.mem ∧
        (Mask.anyActive mask 8 = true → ptr = Bytes.base x.rn s.regs) ∧
        let addr := address x.imm4.toInt lanes ptr
        let desc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs
        (load mask (zt x) lanes addr desc data init).run v = .ok () z ∧
        ∃ (u : State) (result : BitVec vl), Completed (fun i => Mem_read (addr i) 1 desc)
          ((List.range' 0 lanes).filter fun i => Mask.active mask 8 i) v u ∧ z.events = u.events ∧
          ((List.range' 0 lanes).foldlM (m := SailM) (fun a (i : Nat) =>
            if Mask.active mask 8 i then do
              let b ← Mem_read (addr i) 1 desc
              pure (Fill.put i b a)
            else pure (Fill.put i 0#8 a)) init) v = .ok result u ∧
          (Write.writeZ (zt x) result).run u = .ok () z ∧
          ∃ upper : Bool, z.regs = SimdReg.updateZ (zt x)
          (SimdReg.updatedZValue u.regs._Z[zt x] result vl upper) u.regs := by
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran
  obtain ⟨_,u,hr,hm,ph,ok⟩ := sve_memory_finish_ok ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) z ran
  obtain ⟨v,ptr,seed,init,data,vr,vm,_,baseOk,loaded⟩ :=
    Ld1bRegistry.read_walk x s u z matched hr hm ph ok
  unfold transfer at loaded
  refine ⟨x,eq,?_,v,ptr,seed,init,data,vr.trans hr,vm,baseOk,loaded,?_⟩
  · have hv := vr.trans hr
    obtain ⟨back,prem,hI⟩ := sve_walk_frame ram mem inv hv vm
      (Decode.cycleExecReady_sameRegs vr ph)
    have hq := sveByteReadQ_accSVEV2 v false true (x.rn.toNat != 31) seed
    have encV : ThisInstrA64 v.regs := by
      rw [hv]; exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
    have mtV : MatchesChipFull gb10 v.regs := by rw [hv]; exact matched
    let n := Ld1bRegistry.predicateSize (lengthAt s.regs).toNat
    rcases ld1b_walk_profile (pValue (pg x) n s.regs) (zt x) data init n (address x.imm4.toInt n ptr)
        witFp hI.1.1.1.1.user.aarch64 back prem hI hq encV mtV with
      ⟨_,value,good,regs,_⟩ | ⟨_,fault,_⟩
    · cases loaded.symm.trans good
      refine ⟨value,?_⟩
      rw [regs,hv]; rfl
    · cases loaded.symm.trans fault
  exact ld1b_load_reads _ _ _ _ _ _ _ _ _ loaded

end IsaWitness.Chip.GB10
end
