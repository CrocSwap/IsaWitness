/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultChainExact
public import IsaWitness.Chip.GB10.SvePendingLastFault
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000
theorem gb10_sve_chain_last_fault {real : Type} [SailReal real]
    (attempts : List (State × State))
    (selected : ∀ pair ∈ attempts,
      let s := pair.1
      let final := pair.2
      ∃ (w : BitVec 32) (c : Translate.Cfg) (acc : AccessDescriptor) (p : Pattern model),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w ∧ p ∈ patterns ∧
        w &&& p.descriptor.mask = p.descriptor.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL ≠ EL0) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
    ∀ full : attempts.length = 15,
    let pair := attempts[14]'(by omega)
    let s := pair.1
    ∃ (w : BitVec 32) (start : BitVec 64) (wr : Bool),
      rows pair = (List.range' 0 15).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read (start + 15#64) 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro rows counts positive increasing full pair s
  have seq : counts = List.range' 1 15 :=
    (gb10_sve_fault_chain_exact (real := real) attempts selected positive increasing full).1
  have idx : 14 < attempts.length := by omega
  have len : (rows pair).length = 15 := by
    have e : counts[14]? = some 15 := by rw [seq]; rfl
    unfold counts at e
    rw [List.getElem?_map,List.getElem?_eq_getElem idx] at e
    exact Option.some.inj e
  obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ :=
    selected pair (List.getElem_mem idx)
  refine ⟨w,?_⟩
  apply gb10_sve_pending_last_fault H matched host wb aligned view p hp hit ok
    (fun _ => 0) (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) above
  rw [List.length_map,List.length_range']
  change (rows pair).length - 1 = 14
  omega

end IsaWitness.Chip.GB10
end
