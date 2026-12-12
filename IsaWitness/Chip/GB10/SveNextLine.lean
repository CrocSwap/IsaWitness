/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSpanBlocks
public import IsaWitness.Chip.GB10.SveNextFault
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem sve_next_block (prev fault : BitVec 64) (near : (fault - prev).toNat ≤ 15)
    (size count : Nat) (large : 16 ≤ size) (cover : size * count = 2 ^ 64) :
    fault.toNat / size = prev.toNat / size ∨
      fault.toNat / size = (prev.toNat / size + 1) % count := by
  have step := sve_span_blocks prev (i := (fault - prev).toNat) (by omega) size count large cover
  have same : BitVec.ofInt 64 ((fault - prev).toNat : Int) = fault - prev := by
    rw [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  dsimp only at step
  rw [same,BitVec.add_comm,BitVec.sub_add_cancel] at step
  exact step

theorem sve_next_line (prev fault : BitVec 64) (near : (fault - prev).toNat ≤ 15) :
    fault.toNat / 64 = prev.toNat / 64 ∨
      (48 < prev.toNat % 64 ∧ fault.toNat / 64 = (prev.toNat / 64 + 1) % (2 ^ 58)) := by
  rcases sve_next_block prev fault near 64 (2^58) (by decide) rfl with same | nextLine
  · exact .inl same
  · refine .inr ⟨?_,nextLine⟩
    have bound := prev.isLt
    have chain := congrArg BitVec.toNat (BitVec.sub_add_cancel fault prev)
    rw [BitVec.toNat_add] at chain
    omega

theorem gb10_sve_next_line {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ va : BitVec 64, some va.toNat ∉ rows.map Prod.fst ∧
      (∀ row ∈ rows, let prev := BitVec.ofNat 64 (row.1.getD 0)
        va.toNat / 64 = prev.toNat / 64 ∨
          (48 < prev.toNat % 64 ∧ va.toNat / 64 = (prev.toNat / 64 + 1) % (2 ^ 58))) ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  obtain ⟨va,fresh,near,failed⟩ := gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  exact ⟨va,fresh,fun row h => sve_next_line _ _ (near row h).2,failed⟩

end IsaWitness.Chip.GB10
end
