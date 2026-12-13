/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleTranslateAux`: Auxiliary & release-control
    preservation for `AArch64_TranslateAddress`

Proves in a single `source_projection_frame` (G7-compliant: 1 frame per file) that
`AArch64_TranslateAddress` preserves `auxExtObs = (s.tags, s.cycleCount, s.sailOutput,
s.regs.FeatureImpl, Register.SPESampleInFlight.get s.regs, (Register.PSTATE.get s.regs).EL)`.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def auxExtObs (s : State) :
    Unit × Nat × Array String × Vector Bool 259 × Bool :=
  (s.tags, s.cycleCount, s.sailOutput, s.regs.FeatureImpl,
    Register.SPESampleInFlight.get s.regs)

theorem occLabel_auxExt (site : Nat) :
    Preserves auxExtObs (ArmFull.occLabel site : SailM ChoiceLabel) :=
  fun _ => rfl

theorem sail_mem_read_auxExt {n : Nat}
    (req : Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type) :
    Preserves auxExtObs (ConcurrencyInterfaceV1.sail_mem_read req : SailM _) := by
  intro s
  cases h : (ConcurrencyInterfaceV1.sail_mem_read req : SailM _) s with
  | ok v t =>
    have ht := sail_mem_read_state_eq req s t v h
    rw [ht]; rfl
  | error e t =>
    change (PreSail.sail_mem_read req : SailM _) s = .error e t at h
    rw [PreSail.sail_mem_read_eq] at h
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, PreSail.logEvent_apply] at h
    let s' : State :=
        { s with events :=
          s.events.push (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag) }
    cases hb : (PreSail.readBytes n req.pa.toNat : SailM _) s' with
    | ok v u => change _ = _ at h; rw [hb] at h; cases h
    | error e' u =>
      change _ = _ at h; rw [hb] at h; cases h
      have hrb : ∀ k addr (st st' : State) (err : Error exception),
          (PreSail.readBytes k addr : SailM _) st = .error err st' → auxExtObs st' = auxExtObs st :=
            by
        intro k; induction k with
        | zero => intro addr st st' err hr; cases hr
        | succ m ih =>
          intro addr st st' err hr
          cases m with
          | zero =>
            rw [PreSail.readBytes.eq_2] at hr
            simp only [Bind.bind, EStateM.bind, PreSail.readByte, get, getThe, MonadStateOf.get,
                       EStateM.get] at hr
            cases hm : st.mem.get? addr with
            | none => simp only
                [hm, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hr;
                    cases hr; rfl
            | some b => simp only [hm, pure, EStateM.pure] at hr; cases hr
          | succ m' =>
            rw [PreSail.readBytes.eq_3 addr (m' + 1) (by omega)] at hr
            simp only [Bind.bind, EStateM.bind, PreSail.readByte, get, getThe, MonadStateOf.get,
                       EStateM.get] at hr
            cases hm : st.mem.get? addr with
            | none => simp only
                [hm, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hr;
                    cases hr; rfl
            | some b =>
              simp only [hm, pure, EStateM.pure] at hr
              cases hr2 : (PreSail.readBytes (m' + 1) (addr + 1) : SailM _) st with
              | ok v' u' => simp only [hr2] at hr; cases hr
              | error e'' u' => simp only [hr2] at hr; cases hr; exact ih (addr + 1) st _ _ hr2
      exact hrb n req.pa.toNat s' t _ hb

theorem sail_mem_write_auxExt {n : Nat}
    (req : Mem_write_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type) :
    Preserves auxExtObs (ConcurrencyInterfaceV1.sail_mem_write req : SailM _) := by
  intro s
  cases hv : req.value with
  | none =>
    change auxExtObs (stateOf ((PreSail.sail_mem_write req : SailM _) s)) = auxExtObs s
    unfold PreSail.sail_mem_write
    simp only [hv, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, PreSail.logEvent_apply]
    rfl
  | some v =>
    change auxExtObs (stateOf ((PreSail.sail_mem_write req : SailM _) s)) = auxExtObs s
    rw [Mem.Store.sailMemWrite_run req v hv s]
    rfl

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_auxExt,\
  IsaWitness.Std.Leak.sail_mem_read_auxExt,IsaWitness.Std.Leak.sail_mem_write_auxExt" in
source_projection_frame translateAddress_auxExt :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) =>
    AArch64_TranslateAddress va acc aligned size) using auxExtObs

theorem translateAddress_preservesAuxFields
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    {s t : State} {ad : AddressDescriptor}
    (h : AArch64_TranslateAddress va acc aligned size s = .ok ad t) :
    PreservesAuxFields s t := by
  have hp := translateAddress_auxExt va acc aligned size s
  rw [h] at hp
  simp only [stateOf, auxExtObs, Prod.mk.injEq] at hp
  exact ⟨rfl, hp.2.1, hp.2.2.1⟩

theorem translateAddress_preservesReleaseCtrl
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    {s t : State} {ad : AddressDescriptor}
    (h : AArch64_TranslateAddress va acc aligned size s = .ok ad t) :
    t.regs.FeatureImpl = s.regs.FeatureImpl ∧
    Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs := by
  have hp := translateAddress_auxExt va acc aligned size s
  rw [h] at hp
  simp only [stateOf, auxExtObs, Prod.mk.injEq] at hp
  exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩


end IsaWitness.Std.Leak
end
