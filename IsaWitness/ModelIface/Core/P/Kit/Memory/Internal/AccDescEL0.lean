/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.AccDescEL0
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MpamEL0
import IsaWitness.ModelIface.Core.P.Model.ModelGenRun

@[expose] public section

-- CORE: the access descriptor of an EL0 general-purpose access, as a program.
/-!
# The access descriptor of an EL0 general-purpose access, as a program (schema v2.4, F2)

At EL0, on a state whose security encoding is valid and that runs in AArch64, `CreateAccDescGPR` is
one draw of a
whole `AccessDescriptor` at site 769 (six of its fields stay the draw's, see `Memory/AccDesc`), a
register-dependent
list of value-unused draws (`accSites`: the security state and MPAM computations), and a pure record
built from the
registers (`accGPR0`). `accGPRProg` is that program in continuation form (`choose`, `skip`, `peek`);
its run equals
the model's (`createAccDescGPR_run`, `accGPRProg_run`). The descriptor's kind (`acctype`, `read`,
`write`, `acqsc`,
`relsc`, `exclusive`, `atomicop`, ...) is kept field by field, so a memory call sees exactly the
model's descriptor.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section

theorem adDraw_pure (l : ChoiceLabel) (t : State) : ∃ v, undefined_AccessDescriptor l () t = .ok v t
    := ⟨_, rfl⟩

theorem adDraw_eq (s : State) :
    undefined_AccessDescriptor (nextLabel 769 s) () (bumpState 769 s) = .ok (adDraw s) (bumpState
        769 s) := by
  obtain ⟨v, hv⟩ := adDraw_pure (nextLabel 769 s) (bumpState 769 s)
  simp [adDraw, hv]

theorem securityStateAtEL_run' (el : BitVec 2) (hel : el = EL0) (s : State) (h32 : noAArch32Above
    s.regs)
    (hv : SecurityEncodingValid s.regs) :
    SecurityStateAtEL el s = .ok (security0 s.regs) (skipState (security0Sites s.regs) s) := by
  subst hel; rw [securityStateAtEL0_run s h32 hv, security0State_eq s h32]

theorem genMpamCur_run (r : Regs) (s : State) (hs : s.regs = r) (h0 : r.PSTATE.EL = EL0)
    (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMcurEL .AccessType_GPR s = .ok (mpamGPR0 r) (skipState (mpamGPR0Sites r) s) := by
  subst hs
  unfold GenMPAMcurEL
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s) rfl).trans ?_
  show GenMPAMatEL _ s.regs.PSTATE.EL s = _
  rw [h0]
  exact genMpamGPR_run s.regs h32 h64 s rfl hv hn

/-- `CreateAccDescGPR` at EL0. -/
theorem createAccDescGPR_run (memop : MemOp) (nontemporal privileged tagchecked : Bool) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    CreateAccDescGPR memop nontemporal privileged tagchecked s =
      .ok (accGPR0 memop nontemporal privileged tagchecked (adDraw s) s.regs)
        (skipState (accSites s.regs) (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (security0Sites s.regs) s1
  let t2 := skipState (mpamGPR0Sites s.regs) t1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  have ht2 : t2.regs = s.regs := by simp [t2, ht1, skipState_regs]
  rw [createAccDescGPR_eq]
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
  refine (bind_okS (genMpamCur_run s.regs t1 ht1 h0 h32 h64 hv hn)).trans ?_
  refine (bind_okS (a := accEL privileged s.regs) (s' := t2) ?_).trans ?_
  · cases privileged <;> simp [accEL, bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure,
      ht2, t2]
  refine (bind_okS (a := tmeFlag s.regs) (s' := t2) ?_).trans ?_
  · refine (bind_okS (show HaveTME () t2 = .ok (featureAt s.regs .FEAT_TME) t2 by
      rw [HaveTME, feature_run, ht2])).trans ?_
    cases hT : featureAt s.regs .FEAT_TME
    · simp [tmeFlag, hT, pure, EStateM.pure]
    · simp [tmeFlag, hT, bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, ht2]
  simp only [accSites, skipState_append]
  rfl

theorem accGPRProg_run (memop : MemOp) (nontemporal privileged tagchecked : Bool) (k :
    AccessDescriptor → Prog)
    (s : State) :
    (accGPRProg memop nontemporal privileged tagchecked k).run s =
      (k (accGPR0 memop nontemporal privileged tagchecked (adDraw s) s.regs)).run
        (skipState (accSites s.regs) (bumpState 769 s)) := by
  simp only [accGPRProg, Prog.run_choose, Undef.run, ModelGen.run_AccessDescriptor, adDraw_eq,
      Prog.run_skip, Prog.run_peek,
    bump_regs, skipState_regs]


end

end IsaWitness.Std.Mem
