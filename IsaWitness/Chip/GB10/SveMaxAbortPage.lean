/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMaxAbortVA
public import IsaWitness.Chip.GB10.St1bBiLastCall
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBrLastCall
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public import IsaWitness.Chip.GB10.St1bBrFifteen
public import IsaWitness.Chip.GB10.St1bBiFifteen
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_max_abort_page {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ before newMem k (changed : List (BitVec 64)), final.regs.PSTATE.EL ≠ EL0 → k < bytes.length →
      changed.Nodup → changed.length = 14 →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      ∃ (start : BitVec 64) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State)
        (d : AccessDescriptor) (byte : BitVec 8),
        (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,true) ∧
        ((start + 15#64).toNat / 4096 = start.toNat / 4096 ↔ start.toNat % 4096 < 4081) ∧
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z := by
  intro project accesses bytes commit before newMem k changed above strict unique size diff
  obtain ⟨start,dr,f,t,z,u,d,b,head,call⟩ :=
    gb10_sve_max_abort_va H matched host wb aligned view p hp hit ok
      project before newMem k changed above strict unique size diff
  refine ⟨start,dr,f,t,z,u,d,b,head,?_,call⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  have lt := start.isLt
  omega

end IsaWitness.Chip.GB10
end
