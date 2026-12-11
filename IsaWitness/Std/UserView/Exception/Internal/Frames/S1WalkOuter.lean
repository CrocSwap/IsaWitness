/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkFacts
public import IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkFrames
public import IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkInner
import all IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkAllE
import all IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkFacts
import all IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkInner
import IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultLeaves
public import IsaWitness.Std.Model.Closure.Core
import IsaWitness.Std.Arch.Translate.Internal.Wf
meta import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate.Loop.WalkLoopBodies
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- Value facts from a value-only `OkAll` proof plus a snapshot frame. -/
theorem AllS.ofOkAll {α : Type} {base : State} {m : SailM α} {P : α → Prop}
    (fr : Preserves walkSnapshot m) (ok : OkAll m P) : AllS base P m := by
  intro s hs v t hr
  have := fr s
  rw [hr] at this
  exact ⟨this.trans hs, ok s v t hr⟩

/-- Invariant on the outer walk loop state
`(aligned, descaddress, descriptor, desctype, fault, s1aarch64, s2fs1mro, skl, walkaddress, walkstate)`. -/
def OuterInv (acc : AccessDescriptor) {N : Nat}
    (y : Bool × FullAddress × BitVec N × DescriptorType × FaultRecord × Bool × Bool × BitVec 2 ×
      AddressDescriptor × TTWState) : Prop :=
  ShapeOK acc y.2.2.2.2.1 ∧ LevelOK y.2.2.2.2.2.2.2.2.2.level

/-- What every outer-loop body output adds: the returned fault's level is in range. -/
def OuterOut {N : Nat}
    (y : Bool × FullAddress × BitVec N × DescriptorType × FaultRecord × Bool × Bool × BitVec 2 ×
      AddressDescriptor × TTWState) : Prop :=
  LevelOK y.2.2.2.2.1.level

open Lean Meta Elab Tactic in
/-- Succeeds iff the goal's program is `x >>= k` and `x`'s head constant is `f` (syntactic, no unfolding). -/
local elab "w_xhead " f:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let x := (p.getArg! 4).consumeMData.headBeta
  let n ← resolveGlobalConstNoOverload f
  unless x.getAppFn.constName? == some n do throwError "bound head mismatch"

open Lean Meta Elab Tactic in
/-- Succeeds iff the bound action is `liftM (g ..)` with `g`'s head constant `f`. -/
local elab "w_xlift " f:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let x := (p.getArg! 4).consumeMData.headBeta
  unless x.getAppFn.constName? == some ``liftM do throwError "not a lift"
  let inner := x.appArg!.consumeMData.headBeta
  let n ← resolveGlobalConstNoOverload f
  unless inner.getAppFn.constName? == some n do throwError "lifted head mismatch"

open Lean Meta Elab Tactic in
/-- When the goal's program is `x >>= k` and `x` is a `let`/`have`, substitute `x`'s head lets (value lets only
inside the bound action, so join points elsewhere are untouched). -/
local elab "w_xzeta" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let x0 := (p.getArg! 4).consumeMData
  let mut x := x0.headBeta.consumeMData
  unless x.isLet || x0.isHeadBetaTarget do throwError "bound action is not a let or beta-redex"
  while x.isLet do
    x := (x.letBody!.instantiate1 x.letValue!).headBeta.consumeMData
  let p' := mkAppN p.getAppFn (p.getAppArgs.set! 4 x)
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p'))]

set_option hygiene false in
/-- One head-directed step for an `AllE`/`AllS` goal. -/
local macro "w_step" tlb:ident rme:ident : tactic => `(tactic| first
  | exact trivial
  | (w_xhead Functor.map;
      refine AllE.bind (AllE.mapFst (P := fun x => x = _) (fun _ _ => rfl) (allS_fetch $rme $tlb _ _ _ _ _ _))
          (fun r hv => ?_); rcases r with ⟨r1, r2⟩; dsimp only at hv; subst hv)
  | (w_xhead ArmFull.sailUntilFuelM;
      refine AllE.bind (s1CasLoop64_shape _ _ _ _ _ _ _ _ _ _ d128 haft ?_) (fun y hy => ?_))
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_casesOn
  | ev_cases
  | (w_xlift ArmFull.readReg; refine AllE.bind (AllE.lift (allS_readTlb $tlb)) (fun _ hv => ?_); subst hv)
  | (w_xlift ArmFull.Functions.HaveRME; refine AllE.bind (AllE.lift (allS_haveRME $rme)) (fun _ hv => ?_); subst hv)
  | (w_xhead ite; first
      | refine AllE.ite_bind (fun hc => absurd hc (by decide)) (fun _ => ?_)
      | refine AllE.ite_bind (fun _ => ?_) (fun hc => absurd hc (by decide))
      | refine AllE.ite_bind (fun _ => ?_) (fun _ => ?_))
  | (w_xhead Pure.pure; refine AllE.pure_bind ?_)
  | (w_xhead Prod.casesOn; dsimp -zeta only)
  | w_xzeta
  | (w_xhead ArmFull.SailME.throw; refine AllE.throw_bind ?_)
  | (w_xhead Bind.bind; refine AllE.bind_assoc ?_)
  | (w_xhead Functor.map;
      refine AllE.bind (AllE.mapFst (P := fun x => x = CreatePhysMemRetStatus .Fault_None) (fun _ _ => rfl)
            (AllS.ofOkAll (S1WF.ArmFull.Functions.PhysMemRead _ _ _ _) (physRead_noFault _ _ _ _)))
          (fun r hv => ?_); rcases r with ⟨r1, r2⟩; dsimp only at hv; subst hv)
  | (w_xhead liftM; refine AllE.bind (Q := fun _ => True) (AllE.lift (AllS.ofPreserves (by ev_known S1WF)))
      (fun _ _ => ?_))
  | (w_xhead Functor.map; refine AllE.bind (Q := fun _ => True)
      (AllE.map _ (AllE.lift (AllS.ofPreserves (by ev_known S1WF)))) (fun _ _ => ?_))
  | (ev_head ite; first
      | refine AllE.ite (fun hc => absurd hc (by decide)) (fun _ => ?_)
      | refine AllE.ite (fun _ => ?_) (fun hc => absurd hc (by decide))
      | refine AllE.ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; refine AllE.pure ?_)
  | (ev_head ArmFull.SailME.throw; refine AllE.throw ?_)
  | (ev_head ArmFull.SailME.run; refine AllS.run ?_)
  | with_reducible rfl
  | (simp only [WalkGoal, ShapeOK, LevelOK, AllowedStatus, CasInv, OuterInv, OuterOut] at *; done)
  | (simp_all only [WalkGoal, ShapeOK, LevelOK, AllowedStatus, CasInv, OuterInv, OuterOut, true_or, or_true, and_true, true_and]; done))

/-- `FetchDescriptor` on the RME-off path returns the incoming fault record. -/
theorem allS_fetch {base : State} (rme : featureAt base.regs .FEAT_RME = false)
    (tlb : Register.__tlb_enabled.get base.regs = false)
    (ee : BitVec 1) (wa : AddressDescriptor) (wacc : AccessDescriptor) (f : FaultRecord) (N : Nat)
    (ti : TranslationInfo) :
    AllS base (fun r => r.1 = f) (FetchDescriptor ee wa wacc f N ti) := by
  unfold FetchDescriptor
  repeat' (w_step tlb rme)

/-- The outer walk loop body (one level of the walk) keeps the invariant and sets the fault level. -/
theorem s1Loop1Body_shape {base : State} (tlb : Register.__tlb_enabled.get base.regs = false)
    (rme : featureAt base.regs .FEAT_RME = false) (wp : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (ws0 : TTWState) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1)
    (x : Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × Bool × Bool × BitVec 2 ×
      AddressDescriptor × TTWState) (hx : OuterInv acc x) :
    AllE base (fun y => OuterInv acc y ∧ OuterOut y) (WalkGoal acc)
      (s1_loop1_body wp va .Regime_EL20 acc 64 ws0 x) := by
  obtain ⟨aligned, descaddress, descriptor, desctype, fault, s1a, s2m, skl, waddr, ws⟩ := x
  simp only [OuterInv] at hx
  unfold s1_loop1_body
  repeat' (w_step tlb rme)

set_option hygiene false in
/-- Assembly steps (outer loop, initial walk state) before the common step. -/
local macro "w_step2" tlb:ident rme:ident acc:ident : tactic => `(tactic| first
  | (w_xhead ArmFull.sailUntilFuelM;
      refine AllE.bind (AllE.until (I := OuterInv $acc) (J := OuterOut) _ ?_
          (fun x hx => s1Loop1Body_shape $tlb $rme _ _ _ _ d128 haft x hx) (fun x => ?_)) (fun y hy => ?_);
      all_goals try obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := y)
  | (w_xlift ArmFull.Functions.AArch64_S1InitialTTWState;
      refine AllE.bind (AllE.lift (AllS.ofOkAll (S1WF.ArmFull.Functions.AArch64_S1InitialTTWState _ _ _ _)
          (initialWalk_level _ _ _ _))) (fun w hw => ?_))
  | (ev_head s1_loop1_condition; unfold s1_loop1_condition)
  | w_step $tlb $rme)

/-- The whole EL20 64-bit stage-1 walk, as a snapshot-carrying result property. -/
theorem s1Walk_allS (base : State) (tlb : Register.__tlb_enabled.get base.regs = false)
    (rme : featureAt base.regs .FEAT_RME = false) (f : FaultRecord) (wp : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor)
    (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1)
    (start0 : 0 ≤ AArch64_S1StartLevel wp) (start3 : AArch64_S1StartLevel wp ≤ 3)
    (shape : ShapeOK acc f) :
    AllS base (WalkGoal acc) (AArch64_S1Walk f wp va .Regime_EL20 acc 64) := by
  rw [show AArch64_S1Walk f wp va .Regime_EL20 acc 64 = _ from funext (s1_source f wp va .Regime_EL20 acc 64)]
  refine AllS.run ?_
  simp only [ShapeOK, AllowedStatus] at shape
  repeat' (w_step2 tlb rme acc)
  all_goals (try simp only [WalkGoal, ShapeOK, LevelOK, AllowedStatus, OuterInv, OuterOut] at *)
  all_goals (try (obtain ⟨h1, h2, h3, h4⟩ := shape))
  all_goals (try simp_all)
  all_goals (try omega)
  all_goals (try (split <;> simp_all <;> omega))
  all_goals (try (split <;> split <;> simp_all <;> omega))

/-- **The EL20 64-bit stage-1 walk return contract.** With TLB modelling off, RME off, `d128 = 0`,
`haft = 0` and an in-range start level, every successful or early return of the walk, from an incoming
stage-one, no-GPC fault with an allowed status, keeps `access`, `secondstage` and `gpcf`, has level 0..3
(also on `Fault_None`) and an allowed status; TLB modelling and RME stay off. -/
theorem s1Walk_host_fault (f : FaultRecord) (wp : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (s t : State) (tlb : Register.__tlb_enabled.get s.regs = false)
    (rme : featureAt s.regs .FEAT_RME = false) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1)
    (start0 : 0 ≤ AArch64_S1StartLevel wp) (start3 : AArch64_S1StartLevel wp ≤ 3)
    (fields : f.access = acc ∧ f.secondstage = false ∧ f.gpcf.gpf = .GPCF_None)
    (code : AllowedStatus f) (out : FaultRecord × AddressDescriptor × TTWState × BitVec 64)
    (actual : AArch64_S1Walk f wp va .Regime_EL20 acc 64 s = .ok out t) :
    (out.1.access = acc ∧ out.1.secondstage = false ∧ out.1.gpcf.gpf = .GPCF_None) ∧
      (0 ≤ out.1.level ∧ out.1.level ≤ 3) ∧ AllowedStatus out.1 ∧
      (Register.__tlb_enabled.get t.regs = false ∧ featureAt t.regs .FEAT_RME = false) := by
  obtain ⟨same, ⟨a, b, c, d⟩, l⟩ := s1Walk_allS s tlb rme f wp va acc d128 haft start0 start3
    ⟨fields.1, fields.2.1, fields.2.2, code⟩ s rfl out t actual
  exact ⟨⟨a, b, c⟩, l, d, (tlb_of_snapshot same).trans tlb, (feature_of_snapshot same _).trans rme⟩


end IsaWitness.Std.UserView.Decode.CacheWalk
