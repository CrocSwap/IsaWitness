/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrIndexed
public import IsaWitness.Chip.GB10.Ld1bBrExactQuery
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.Ld1bBrActive
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem setup_frame (m : BitVec 16) (b : BitVec 64) :
    Footprint.Frames [.gpr 0,.p 0,.z 0] (fun r => SimdReg.updateZ 0 123 (setup m b r)) := by
  intro r
  simp only [Footprint.restore,List.foldl,Loc.copy,setup,Write.updateP,SimdReg.updateZ]
  congr 1
  all_goals apply Vector.ext; intro n hn; by_cases h : n = 0 <;> simp [h]

public theorem start_phase (m : BitVec 16) (b : BitVec 64) : CycleExecReady (start m b) :=
  cycleExecReady_frames_disjoint _ _ (setup_frame m b)
    CntbRegistry.start (by decide +kernel) (CntbRegistry.inv []).1.1.1

public theorem start_matches (m : BitVec 16) (b : BitVec 64) : MatchesChipFull gb10 (start m b).regs :=
  (vheWitnessMatches (-1)).full

public theorem transfer_witness :
    let b := 0x8000000000000000#64
    let s := start 1 b
    (decoder Empty).select query = some ld1bBrKey ∧ encode fields = query.word ∧
    Ready ld1bBr s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (SimdLength.lengthAt s.regs).toNat = 128 ∧ fields.rm ≠ 31#5 ∧ fields.rn.toNat ≠ 31 ∧
    pValue (pg fields) 16 s.regs = 1#16 ∧ Mask.anyActive (pValue (pg fields) 16 s.regs) 8 = true ∧
    address (base fields.rn s.regs, offset fields.rm s.regs) 0 = 0#64 ∧
    ∃ v : BitVec 8, s.mem.get? 0x20000 = some v ∧ ∃ t : State,
      t.regs._Z[0].extractLsb' 0 128 = v.zeroExtend 128 ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) s = .ok () t := by
  let b := 0x8000000000000000#64
  let s := start 1 b
  have phase : CycleExecReady s := start_phase 1 b
  have matched : MatchesChipFull gb10 s.regs := start_matches 1 b
  have pm : pValue (pg fields) 16 s.regs = 1#16 := mask_value 1 b
  have addr : address (base fields.rn s.regs,offset fields.rm s.regs) 0 = 0#64 := by
    have hr : base fields.rn s.regs = b := by
      change ((CntbRegistry.start.regs.gpr.set 0 b)[0]?).getD 0 = b
      simp
    have ho : offset fields.rm s.regs = b := hr
    rw [hr,ho]
    decide +kernel
  obtain ⟨sel,e,_,_,_,_,_,_,x,_,c,_,_,v,t,byte,_,_,_,_,low,runOk⟩ := registered_indexed
  exact ⟨sel,encoding,ready 1 b,phase,thisInstrA64_iff.2 rfl,matched,by decide +kernel,
    by decide +kernel,by decide +kernel,pm,by rw [pm]; decide +kernel,addr,v,byte,t,low,
    fun real _ => (runOk real).2⟩

end IsaWitness.Chip.GB10.Ld1bBrRegistry
