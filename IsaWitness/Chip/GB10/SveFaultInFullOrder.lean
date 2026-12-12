/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultRange
public import IsaWitness.Chip.GB10.SveFullStart
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_fault_in_full_order {real : Type} [SailReal real]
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
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    let fullRows := (dataVATraceV3 (eventDelta s₂ final₂)).map addr
    ∃ (va : BitVec 64) (j : Nat), j < 16 ∧ fullRows[j]? = some va ∧
      (∀ row ∈ first :: rest, ∃ i : Nat, i < j ∧ fullRows[i]? = some (addr row)) ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq full same addr fullRows
  obtain ⟨va,limit,earlier,failed⟩ :=
    gb10_sve_fault_range H matched host wb aligned view p hp hit ok above first rest eq
  obtain ⟨start,wr,head,rows,_⟩ :=
    gb10_sve_full_start H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ full
  rw [head,Option.map_some] at same
  have base : first.1 = some start.toNat := (Option.some.inj same).symm
  have origin : addr first = start := by
    simp only [addr,base,Option.getD_some,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have locate (v : BitVec 64) (h : (v - addr first).toNat < 16) :
      fullRows[(v - addr first).toNat]? = some v := by
    rw [origin] at h ⊢
    unfold fullRows
    rw [rows,List.map_map,List.getElem?_map,List.getElem?_eq_getElem (by simpa using h),
      List.getElem_range',Option.map_some]
    simp only [Nat.zero_add,Nat.one_mul]
    change some (BitVec.ofNat 64 (start + BitVec.ofInt 64 (v - start).toNat).toNat) = some v
    rw [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,
      BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.sub_add_cancel]
  have bound : (va - addr first).toNat < 16 := Nat.lt_succ_of_le limit
  refine ⟨va,_,bound,locate va bound,?_,failed⟩
  intro row mem
  have lt : (addr row - addr first).toNat < (va - addr first).toNat := earlier row mem
  exact ⟨_,lt,locate _ (Nat.lt_trans lt bound)⟩

end IsaWitness.Chip.GB10
end
