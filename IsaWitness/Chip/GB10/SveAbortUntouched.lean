/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFailedByteOld
public import IsaWitness.Chip.GB10.SveFlatUnique
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_abort_untouched {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ k, k < bytes.length →
    let oldAt := fun va : BitVec 64 => ∀ (before newMem : BitVec 64 → BitVec 8),
      (if (true,va) ∈ bytes.take k then newMem va else before va) = before va
    (∀ row ∈ bytes.drop k, oldAt row.2) ∧
      ∃ (va : BitVec 64) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State)
        (d : AccessDescriptor) (byte : BitVec 8),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
        some va.toNat ∉ rows.map Prod.fst ∧ oldAt va := by
  intro above write rows project accesses bytes k strict oldAt
  constructor
  · have unique : (bytes.map Prod.snd).Nodup :=
      (gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).1
    have both : ((bytes.take k ++ bytes.drop k).map Prod.snd).Nodup := by
      rw [List.take_append_drop]
      exact unique
    rw [List.map_append] at both
    intro row later before newMem
    apply ite_eq_right
    intro earlier
    exact (List.pairwise_append.mp both).2.2 _ (List.mem_map.mpr ⟨_,earlier,rfl⟩)
      _ (List.mem_map.mpr ⟨_,later,rfl⟩) rfl
  · rcases gb10_sve_failed_byte_old H matched host wb aligned view p hp hit ok above write with
      ⟨empty,_⟩ | ⟨va,drawn,sF,sX,z,u,d,byte,reach,dec,call,absent,old⟩
    · have nil : rows = [] := empty
      simp [bytes,accesses,nil] at strict
    · exact ⟨va,drawn,sF,sX,z,u,d,byte,reach,dec,call,absent,fun mem new => old mem new k⟩

end IsaWitness.Chip.GB10
end
