/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiInactiveRelease
public import IsaWitness.Chip.GB10.St1bBiTransferRelease

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open IsaWitness.Std.RegistryV2 IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes

theorem gb10_st1bBi_query_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey) (eq : encode x = q.word) (ready : Ready st1bBi s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (callback : (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
      Mask.anyActive (pValue (pg x)
        (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs) (width x) = true →
      ∀ (t u : State) (seed : AccessDescriptor),
      t.regs = Register.SEE.set st1bBi.seeIndex s.regs → CycleExecReady t →
      u.regs = t.regs → u.mem = t.mem → u.events = t.events → CycleExecReady u →
      let vl := (SimdLength.lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs
      let walk := Bytes.store mask (zValue (zt x) vl t.regs) (width x) (lanes x vl)
        (address x.imm4.toInt (lanes x vl) (Bytes.base x.rn t.regs))
        (Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed t.regs)
      DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) :
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  by_cases off : Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = false
  · exact gb10_st1bBi_inactive_release q x s sel eq ready phase latch matched (.inl off)
  by_cases bad : x.rn.toNat = 31 ∧ LdstKit.spBad s.regs = true
  · exact gb10_st1bBi_inactive_release q x s sel eq ready phase latch matched (.inr bad)
  have safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false := by
    by_cases sp : x.rn.toNat = 31
    · exact .inr (by simpa using (fun h => bad ⟨sp,h⟩ : LdstKit.spBad s.regs ≠ true))
    · exact .inl sp
  obtain ⟨active, result⟩ := sve_selected_word q st1bBi
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))) sel ready
  refine ⟨active, result, ?_⟩
  rw [← eq]
  apply gb10_st1bBi_transfer_release x s ready phase latch matched safe (by simpa using off)
  exact callback safe (by simpa using off)

end IsaWitness.Chip.GB10
end
