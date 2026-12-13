/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Restoring
public import IsaWitness.ModelIface.Core.P.Kit.SysTableCore
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.S06C1P1
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.S06C1P2
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.S06C1P3
import IsaWitness.ModelIface.Core.P.Model.Agree
import IsaWitness.ModelIface.Core.P.Model.Run
import IsaWitness.ModelIface.Core.P.Kit.SysTableCore.Defs
import IsaWitness.ModelIface.Core.P.Kit.SysTableCore
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Defs
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.S06C1P1
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.S06C1P2
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.S06C1P3
@[expose] public section

/-! # The MSR source wrapper under model v10's restoring try (R6, D490)

Model v10 (patch 012) calls the AutoGen write handler through
`AArch64_AutoGen_SysRegWriteRestoringXt`, which
restores `X[t]` before rethrowing when its `restore_xt` argument is `true`. That argument is the
wrapper's
`restore` flag: `true` only if the staged value differs from a second read of `X[t]`. Between the
two reads run
`PMUCounterMask` and two oracle draws, and none of them writes a general-purpose register (for
`PMUCounterMask`,
its generated summary). So `restore` is always `false`, the try rethrows unchanged, and the v10
wrapper equals the
v9-shaped `rawWrite`. `rawWriteT` is `rawWrite` with the handler given `restore` and the saved
value, plus a tail
after the restore (`pure ()` for `rawWrite`; the reset selectors use a TakeReset tail).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false


theorem rawWrite_eq_rawWriteT (t : BitVec 5) (h : BitVec 2 → SailM Unit) :
    rawWrite t h = rawWriteT t (fun el _ _ => h el) (fun _ => pure ()) := rfl

/-- `PMUCounterMask` writes no general-purpose register (its generated summary writes three lazy
  integers). -/
theorem pmuCounterMask_gpr (s s' : State) (m : BitVec 64) (h : PMUCounterMask () s = .ok m s') (n :
    Nat) :
    s'.regs.gpr[n]? = s.regs.gpr[n]? := by
  have h0 := IsaWitness.Std.SummaryAuto.ok.ArmFull.Functions.PMUCounterMask ()
  unfold SummaryPhase0.RespectsP SummaryPhase0.Respects at h0
  have hR := (h0 s).1
  rw [h] at hR
  by_cases hn : n < 31
  · have hout : SummaryPhase0.Outside
      IsaWitness.Std.SummaryAuto.sig.ArmFull.Functions.PMUCounterMask.writes
        (Loc.gpr ⟨n, hn⟩) := by
      intro w hw
      simp only [IsaWitness.Std.SummaryAuto.sig.ArmFull.Functions.PMUCounterMask, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> rfl
    have ha := agree_gpr (hR _ hout) ⟨n, hn⟩ (List.mem_singleton_self _)
    simp only [resultState] at ha
    simp only [Vector.getElem?_eq_getElem hn]
    exact congrArg some ha.symm
  · simp [hn]

/-- The wrapper's `restore` is always `false`: handlers that agree when it is `false` give the same
  wrapper. -/
theorem rawWriteT_restore_dead (t : BitVec 5) (k k' : BitVec 2 → Bool → BitVec 64 → SailM Unit)
    (tail : BitVec 64 → SailME Unit Unit) (hk : ∀ el b, k el false b = k' el false b) :
    rawWriteT t k tail = rawWriteT t k' tail := by
  funext s
  simp only [rawWriteT, liftInt, liftBits, liftBool, enterLift]
  simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_int_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
    Regs.x_read64_total_spec _ _ t.isLt]
  cases hm : PMUCounterMask () (bumpState 2897 s) with
  | error e s1 => rfl
  | ok a s1 =>
    dsimp only
    obtain ⟨v, hv⟩ := undef_pure (.bits 64) trivial (nextLabel 2898 s1) (bumpState 2898 s1)
    obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2899 (bumpState 2898 s1))
      (bumpState 2899 (bumpState 2898 s1))
    simp only [Undef.run] at hv hb
    rw [hv]
    dsimp only
    rw [hb]
    dsimp only
    have hg : ∀ n, (bumpState 2899 (bumpState 2898 s1)).regs.gpr[n]? = (bumpState 2897
        s).regs.gpr[n]? :=
      fun n => pmuCounterMask_gpr _ _ _ hm n
    simp only [hg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, exceptPureBind, hk]

/-- With `restore_xt = false` the restoring try rethrows unchanged: it is the bare AutoGen handler.
  -/
theorem restoringXt_false (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3)
    (crm : BitVec 4) (t : Int) (v : BitVec 64) :
    AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false v =
      AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t := by
  unfold AArch64_AutoGen_SysRegWriteRestoringXt
  funext s
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, Bool.false_eq_true, ↓reduceIte,
    pure_bind]
  rcases AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s with ⟨a, u⟩ | ⟨e, u⟩
  · rfl
  · cases e <;> rfl

/-- The v10 write wrapper with any tail equals the v9-shaped one around the bare AutoGen handler. -/
theorem rawWriteT_restoringXt (t : BitVec 5) (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (tail : BitVec 64 → SailME Unit Unit) :
    rawWriteT t (fun el r b =>
        AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t.toNat r b) tail =
      rawWriteT t (fun el _ _ => AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t.toNat) tail :=
  rawWriteT_restore_dead t _ _ tail fun el b => restoringXt_false el op0 op1 crn op2 crm t.toNat b

/-- The v10 write wrapper equals `rawWrite` around the bare AutoGen handler. -/
theorem rawWrite_restoringXt (t : BitVec 5) (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) :
    rawWriteT t (fun el r b =>
        AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t.toNat r b)
        (fun _ => pure ()) =
      rawWrite t (fun el => AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t.toNat) := by
  rw [rawWriteT_restoringXt, rawWrite_eq_rawWriteT]

end
end IsaWitness.Std.SysTable

#print axioms IsaWitness.Std.SysTable.rawWriteT_restore_dead
#print axioms IsaWitness.Std.SysTable.restoringXt_false
#print axioms IsaWitness.Std.SysTable.rawWrite_restoringXt
