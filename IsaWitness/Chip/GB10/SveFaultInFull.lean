/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextFault
public import IsaWitness.Chip.GB10.SveFullStart
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_fault_in_full {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
    (dataVATraceV3 (eventDelta s₂ final₂)).length = 16 →
    (dataVATraceV3 (eventDelta s₂ final₂)).head?.map Prod.fst = some first.1 →
    ∃ va : BitVec 64, some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      some va.toNat ∈ (dataVATraceV3 (eventDelta s₂ final₂)).map Prod.fst ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq full same
  have pos : 0 < (dataVATraceV3 (eventDelta s final)).length := by simp [eq]
  obtain ⟨va,fresh,near,call⟩ :=
    gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  obtain ⟨start,wr,head,rows,_⟩ :=
    gb10_sve_full_start H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ full
  rw [head,Option.map_some] at same
  have base : first.1 = some start.toNat := (Option.some.inj same).symm
  rw [eq] at near
  have bound := (near first List.mem_cons_self).2
  rw [base] at bound
  change (va - BitVec.ofNat 64 start.toNat).toNat ≤ 15 at bound
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at bound
  refine ⟨va,fresh,?_,call⟩
  rw [rows,List.map_map]
  refine List.mem_map.mpr ⟨(va - start).toNat,by simpa using Nat.lt_succ_of_le bound,?_⟩
  have small : BitVec.ofInt 64 (va - start).toNat = va - start := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega)
      (by exact_mod_cast (show (va - start).toNat < 2 ^ 64 by omega))]
    rfl
  change some (start + BitVec.ofInt 64 (va - start).toNat).toNat = some va.toNat
  rw [small,BitVec.add_comm,BitVec.sub_add_cancel]

end IsaWitness.Chip.GB10
end
