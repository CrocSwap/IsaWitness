/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiTransferWitness
public import IsaWitness.Chip.GB10.St1bBiExactQuery
import IsaWitness.Chip.GB10.St1bBiActiveByte
import all IsaWitness.Chip.GB10.St1bBiTransferWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem reset_see (r : Regs) (old next : Int) :
    Register.SEE.set next (Register.SEE.set old r) = Register.SEE.set next r := by
  simp only [Register.SEE, Regs.ref_Int_set, RegMap.set_set_same]

private theorem completed {a : SailM Unit} {u z : State} (ok : a u = .ok () z)
    (same : z.regs = u.regs) (live : CycleExecReady u) :
    DecoderOutcome a u ∧ CntdTerminal a u := by
  refine ⟨cycleDecodeOutcome_of_ok ok (Decode.cycleExecReady_sameRegs same live),
    ⟨noME_of_ok ok, ?_⟩, ?_⟩
  · rw [ok]
    trivial
  · intro valid
    rw [ok]
    change BttNotReset z.regs
    rwa [same]

/-- The selected immediate ST1B has a non-SP base and an active first lane.
For this concrete mapped state the byte-walk obligation is discharged. -/
public theorem st1bBi_active_sat :
    ∃ (q : Query) (x : Fields) (s : State),
      s = st1bBiTransferState ∧ x = ⟨0,0,0,0,0⟩ ∧
      q.word = 0xe400e000#32 ∧ q.floor = -1 ∧ encode x = q.word ∧
      (decoder Empty).select q = some st1bBiKey ∧
      Ready st1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      (lengthAt s.regs).toNat = 128 ∧ width x = 8 ∧ x.rn.toNat ≠ 31 ∧
      pValue (pg x) 16 s.regs = 1#16 ∧ zValue (zt x) 128 s.regs = 0xab#128 ∧
      Forms.Sve.Mask.anyActive (pValue (pg x) 16 s.regs) (width x) = true ∧
      address x.imm4.toInt (lanes x 128) (base x.rn s.regs) 0 = 4094#64 ∧
      (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
      ∀ (real : Type) [SailReal real],
        DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨q,x,s,_,hs,hx,word,floor,enc,sel,r,phase,latch,mt,vl,w,rn,pm,src,act,addr,_,_,result⟩ :=
    st1bBi_transfer_witness
  refine ⟨q,x,s,hs,hx,word,floor,enc,sel,r,phase,latch,mt,vl,w,rn,pm,src,act,addr,result,?_⟩
  intro real _
  suffices (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
      (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
      DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s from this.2.2
  apply gb10_st1bBi_exact_query q x s sel enc r phase latch mt
  intro _ _ u seed hr hm _ live
  have regs : u.regs = Ld1bRegistry.regsAt 1 4094 2148 (some 0xab) CntbRegistry.start.regs := by
    rw [hr, hs]
    unfold st1bBiTransferState Ld1bRegistry.regsAt
    exact reset_see _ (-1) 2148
  have mem : u.mem = CntbRegistry.start.mem := by rw [hm,hs]; rfl
  obtain ⟨z,ok,same,_⟩ := st1bBi_active_byte u seed regs mem
  rw [hr] at ok
  dsimp only
  rw [vl,src]
  have mask : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (128 : Nat) 8)) s.regs = 1#16 := pm
  rw [mask]
  have ptr : base x.rn s.regs = 4094#64 := by rw [hx,hs]; decide +kernel
  rw [ptr,hx]
  exact completed ok same live

end IsaWitness.Chip.GB10
