/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMaxAbortCut
public import IsaWitness.Chip.GB10.SveFifteenFault
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveFlatUnique
public import IsaWitness.Chip.GB10.SveMaxAbortHidden
public import IsaWitness.Chip.GB10.SveMaxAbortVA
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_last_pending {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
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
        k = 14 ∧ bytes = bytes.take k ++ [(true,start + 14#64)] ∧
        start + 14#64 ∉ (bytes.take k).map Prod.snd ∧
        commit before newMem k (start + 14#64) = before (start + 14#64) ∧
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z := by
  intro project accesses bytes commit before newMem k changed above strict unique size diff
  obtain ⟨start,head,cut,split,absent,unchanged⟩ := gb10_sve_max_abort_hidden
    H matched host wb aligned view p hp hit ok before newMem k changed above strict unique size diff
  obtain ⟨base,drawn,sF,sX,z,u,d,byte,first,reach,dec,call⟩ := gb10_sve_max_abort_va
    H matched host wb aligned view p hp hit ok project before newMem k changed above strict unique size diff
  have same : start = base := by
    apply BitVec.eq_of_toNat_eq
    simpa using head.symm.trans first
  subst base
  exact ⟨start,drawn,sF,sX,z,u,d,byte,head,cut,split,absent,unchanged,reach,dec,call⟩

end IsaWitness.Chip.GB10
end
