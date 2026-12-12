/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiReadPrefix
public import IsaWitness.Chip.GB10.SvePartialUnique
public import IsaWitness.Chip.GB10.SveStrictPrefix
public import IsaWitness.Chip.GB10.SveObservedEvents
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

open Leak Ld1bRegistry Exception.SvcDecode

/-- An exceptional immediate LD1B cycle completes at most fifteen reads,
each from a distinct virtual address. -/
theorem gb10_ld1bBi_fault_unique {real : Type} [SailReal real]
    {s sF sX final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z) :
    let rows := dataVATraceV3 (eventDelta s final)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    (∀ row, rows.count row ≤ 1) ∧ rows.length ≤ 15 := by
  obtain ⟨x,word⟩ := encode_onto w hit
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p (by simp [patterns,p]) hit
  have whole := (gb10_sve_observed_events H reach q eq matched host aligned view ok).2.2.2
  rw [ran] at whole
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at whole
  dsimp only
  rw [whole]
  rcases (gb10_ld1bBi_read_prefix H reach matched aligned view host wb hit z ran x word).2 with
    empty | ⟨_,done,j,rest,_,_,cut,tr,_⟩
  · simp [empty]
  let n := predicateSize (lengthAt s.regs).toNat
  have small : n ≤ 16 := by unfold n; rw [gb10_sve_length matched]; decide
  obtain ⟨a,b,c,d,_⟩ := sve_fault_prefix_unique (Bytes.base x.rn s.regs) (x.imm4.toInt * n)
    n _ (by omega) cut (wr := false) tr
  have len : done.length < n := sve_strict_prefix cut
  exact ⟨a,b,c,d,by rw [tr,List.length_map]; omega⟩

end IsaWitness.Chip.GB10
end
