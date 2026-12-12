/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryFinishError
public import IsaWitness.Chip.GB10.St1bBiFinishTrace
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof SveAccess SimdAccess

/-- With a safe base, a taken exception either comes from the access checks
or the first failing active store, after the indicated completed prefix. -/
theorem gb10_st1bBi_abort_trace {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    let t := {s with regs := Register.SEE.set st1bBi.seeIndex s.regs}
    let bti := featureAt t.regs .FEAT_BTI
    (withVL fun _ => gate bti (EodCases.eodW bti (checkSVE .done))).run t =
      .error (.User (.Error_ExceptionTaken ())) z ∨
    ∃ u : State, u.regs = t.regs ∧ u.mem = s.mem ∧ CycleExecReady u ∧
      (finish x (lengthAt s.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
      St1bBiFault x (lengthAt s.regs).toNat u z := by
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBi.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  rcases sve_memory_finish_error st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBi_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran with
    trap | ⟨_,u,hr,hm,ph,bad⟩
  · exact .inl trap
  · exact .inr ⟨u,hr,hm,ph,bad,st1bBi_finish_trace x _ u (by rw [hr]; exact ready.aarch64)
      ph (encAt u hr) (by rw [hr]; exact matched) ram mem inv hr hm (by rw [hr]; exact safe) z bad⟩

end IsaWitness.Chip.GB10
end
