/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFaultPageCount
public import IsaWitness.Chip.GB10.SveFourteenCandidates
public import IsaWitness.Chip.GB10.SvePageOrder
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
theorem gb10_sve_fourteen_gap {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 14 →
    ∀ (head : Option Nat × Nat × Bool) tail, dataVATraceV3 (eventDelta s final) = head :: tail →
    let first := BitVec.ofNat 64 (head.1.getD 0)
    let rows := dataVATraceV3 (eventDelta s final)
    (∃ k : Nat, k < 14 ∧ some (first + BitVec.ofNat 64 k).toNat ∉ rows.map Prod.fst) →
    let va := first + 15#64
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above count head tail eq first rows gap
  obtain ⟨va,which,near,call⟩ :=
    gb10_sve_fourteen_candidates H matched host wb aligned view p hp hit ok above count head tail eq
  change va = first + 14#64 ∨ va = first + 15#64 at which
  rcases which with rfl | rfl
  · exfalso
    obtain ⟨k,lt,missing⟩ := gap
    obtain ⟨b,wr,h,span⟩ := gb10_sve_first_span H matched host wb aligned view p hp hit ok eq
    have same : first = b := by unfold first; rw [h]; simp
    rw [← same] at span
    let extra := (some (first + BitVec.ofNat 64 k).toNat,1,wr)
    have unique := (gb10_sve_page_order H matched host wb aligned view p hp hit ok).2.1
    have nodup : ((extra :: rows).map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨missing,unique⟩
    have limit := sve_completed_fit first (first + 14#64) wr (rows := extra :: rows)
      (by
        intro row mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact ⟨k,by omega,rfl⟩
        · exact span row old) nodup (by
        intro row mem
        rcases List.mem_cons.mp mem with rfl | old
        · change 0 < (first + 14#64 - BitVec.ofNat 64 (first + BitVec.ofNat 64 k).toNat).toNat ∧
            (first + 14#64 - BitVec.ofNat 64 (first + BitVec.ofNat 64 k).toNat).toNat ≤ 15
          rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
          simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
          have bound := first.isLt
          omega
        · exact near row old)
    unfold rows at limit
    rw [List.length_cons,count,BitVec.add_comm first,BitVec.add_sub_cancel] at limit
    exact absurd limit (by decide)
  · exact call

end IsaWitness.Chip.GB10
end
