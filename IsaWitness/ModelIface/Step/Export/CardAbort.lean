/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarLdpSupply
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairRetrySupply

/-!
# `ModelIface.Step.Export.CardAbort`: data-abort and memory-frame facts the cards cite

The first three theorems have the statement of the named internal theorem
(`type_of%`) and are proved by it. `abortUserProjection_iff` spells out the
content of a data-abort user projection, so that a card reads its components
without unfolding the internal definition.
-/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.Export.CardAbort
set_option autoImplicit false

theorem abortUserProjection_through_userEnd :
    type_of% @IsaWitness.Std.Translate.Proof.abortUserProjection_through_userEnd :=
  @IsaWitness.Std.Translate.Proof.abortUserProjection_through_userEnd

theorem storePost_physFrame :
    type_of% @IsaWitness.Std.Translate.Proof.storePost_physFrame :=
  @IsaWitness.Std.Translate.Proof.storePost_physFrame

theorem readPost_physFrame :
    type_of% @IsaWitness.Std.Translate.Proof.readPost_physFrame :=
  @IsaWitness.Std.Translate.Proof.readPost_physFrame

open IsaWitness.Std.Translate.Proof in
/-- The content of `AbortUserProjection`. -/
theorem abortUserProjection_iff {s t : State} {c : Cfg} {acc : AccessDescriptor}
    {aligned : Bool} {va : BitVec 64} :
    AbortUserProjection s c acc aligned va t ↔
    ∃ (el : BitVec 2) (alt : Alt),
      (el = 1#2 ∨ el = 2#2) ∧
      alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts ∧
      (∃ kind level, alt.outcome = .fault kind level) ∧
      t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      SavedUserSpsr s.regs (t.regs.bank_BitVec_64 (spsrOf el)) ∧
      (∀ i : Fin 31, t.regs.gpr[i] = s.regs.gpr[i]) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 ∧
      t.regs.FPCR = s.regs.FPCR ∧
      t.regs.FPSR = s.regs.FPSR ∧
      (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      t.mem = applyUpdate c.ee s.mem alt.update ∧
      t.tags = s.tags ∧
      (∀ q : Nat, (∀ lu, alt.update = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) →
        t.mem.get? q = s.mem.get? q) :=
  Iff.rfl

end IsaWitness.ModelIface.Step.Export.CardAbort
end
