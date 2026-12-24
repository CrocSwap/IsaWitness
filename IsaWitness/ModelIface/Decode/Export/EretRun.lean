/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Decode.FormsStep.BranchSpecial
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode

/-!
# ERET from the kernel, decoded and executed

`decoded_run`: at EL2 in AArch64 state, not halted, the model decodes the plain ERET, runs its
handler and ends in the handler's end state. The run of the handler is a hypothesis.
-/

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Decode.Export.EretRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

/-- The encoding of ERET without pointer authentication. -/
abbrev eretA64 : BitVec 32 := 0xD69F03E0#32

theorem bind_ok {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {a : α}
    {v : EStateM.Result (Sail.Error exception) State β}
    (h : x s = .ok a t) (g : k a t = v) : (x >>= k) s = v := by
  change EStateM.bind x k s = v
  unfold EStateM.bind
  rw [h]
  exact g

theorem decode_run {real : Type} [SailReal real] {m y : State} {pc : Int}
    (el : m.regs.PSTATE.EL = 2#2) (nrw : m.regs.PSTATE.nRW = 0#1) (bt : m.regs.PSTATE.BTYPE = 0#2)
    (aa64 : featureAt m.regs .FEAT_AA64EL0 = true) (see : Register.SEE.get m.regs < 203)
    (run : execute_aarch64_instrs_branch_unconditional_eret false true
      { m with regs := Register.SEE.set 203 m.regs } = .ok () y) :
    (__DecodeA64 (real := real) pc eretA64 : SailM Unit) m = .ok () y := by
  open IsaWitness.ModelIface.Decode.FormsStep.IntKit in
  rw [decodeCertified_branchExcSys pc m 203 _ (by decide : eretA64 &&& 0xFFFFFFFF#32 = eretA64) (by decide) (by decide) see [] (fun _ h => by cases h) (by decide) rfl]
  let t : State := { m with regs := Register.SEE.set 203 m.regs }
  change decode_eret_aarch64_instrs_branch_unconditional_eret 0#5 31#5 0#1 0#1 t = _
  have eod : __ArmCertEndOfDecode () t = .ok () t := by
    cases b : featureAt t.regs .FEAT_BTI
    · exact hEnd.eod_off t b
    · rw [hEnd.eod_on_btc t b nrw aa64, hEnd.btc_run t b nrw aa64]
      have no : btiFault t = false := by
        have h : t.regs.PSTATE.BTYPE = 0#2 := bt
        simp [btiFault, h]
      rw [no]; rfl
  unfold decode_eret_aarch64_instrs_branch_unconditional_eret
  refine bind_ok (a := t.regs.PSTATE) (t := t) rfl ?_
  have e : t.regs.PSTATE.EL = 2#2 := el
  rw [e]
  exact bind_ok rfl (bind_ok eod run)

theorem tryOk {α : Type} {x : SailM α} {k : exception → SailM α} {s t : State} {a : α}
    (h : x s = .ok a t) : sailTryCatch x k s = .ok a t := by
  unfold sailTryCatch PreSail.sailTryCatch
  simp only [EStateM.tryCatch, h]

theorem exec_step {real : Type} [SailReal real] {m y : State} (halt : Halted () m = .ok false m)
    (dec : ∀ pc, (__DecodeA64 (real := real) pc eretA64 : SailM Unit) m = .ok () y) :
    (ExecuteA64 (real := real) eretA64 : SailM Unit) m = .ok () y := by
  unfold ExecuteA64
  refine bind_ok halt ?_
  rw [ite_eq_right (by simp)]
  exact bind_ok (a := m.regs._PC) (t := m) rfl (dec _)

/-- ERET, decoded and executed: the end state is the one of the handler's run. -/
theorem decoded_run {real : Type} [SailReal real] {m y : State}
    (el : m.regs.PSTATE.EL = 2#2) (nrw : m.regs.PSTATE.nRW = 0#1) (bt : m.regs.PSTATE.BTYPE = 0#2)
    (aa64 : featureAt m.regs .FEAT_AA64EL0 = true) (see : Register.SEE.get m.regs < 203)
    (halt : Halted () m = .ok false m)
    (run : execute_aarch64_instrs_branch_unconditional_eret false true
      { m with regs := Register.SEE.set 203 m.regs } = .ok () y) :
    (__DecodeExecute (real := real) .__A64 eretA64 : SailM Unit) m = .ok () y := by
  unfold __DecodeExecute
  exact tryOk (exec_step halt fun _ => decode_run el nrw bt aa64 see run)

/-- The halt test reads the registers only. -/
theorem halt_run (s : State) : Halted () s = .ok (haltedAt s.regs) s := hEnd.halted_run s

end IsaWitness.ModelIface.Decode.Export.EretRun
