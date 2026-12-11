/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkFacts
public import IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkFrames
public import IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkOuter
import all IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkAllE
import all IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkFacts
import all IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkInner
import all IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkOuter
import all IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultLeaves
import all IsaWitness.Std.UserView.Exception.Internal.Frames.CacheWalkFaultLoop
import IsaWitness.Std.Arch.Translate.Internal.Loop.WalkLoopBodies
public import IsaWitness.Std.Model.Closure.Core
import IsaWitness.Std.Arch.Translate.Internal.Wf
meta import Lean

/-!
# Leaf attributes of the EL20 64-bit stage-1 walk

With TLB modelling and RME off, `d128 = 0` and `haft = 0`, a fault-free return of `AArch64_S1Walk` carries a
walk state that is not allocation-tagged, given that every leaf step decodes non-allocation-tagged attributes
(the leaf fact is chip data, e.g. the measured MAIR, and is a hypothesis here). The initial walk state is
`Untagged`, table steps copy the attributes, and every early return has a non-`Fault_None` status.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate.Loop.WalkLoopBodies
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- A walk state whose memory attributes are not allocation-tagged. -/
def TagOK (ws : TTWState) : Prop := ws.memattrs.tags ≠ .MemTag_AllocationTagged

/-- A walk return: when it reports no fault, its walk state is not allocation-tagged. -/
def TagGoal {N : Nat} (r : FaultRecord × AddressDescriptor × TTWState × BitVec N) : Prop :=
  r.1.statuscode = .Fault_None → TagOK r.2.2.1

theorem walkMemAttrs_tags (sh irgn orgn : BitVec 2) :
    OkAll (WalkMemAttrs sh irgn orgn) (fun m => m.tags = .MemTag_Untagged) := by
  unfold WalkMemAttrs
  repeat refine OkAll.bind fun _ => ?_
  exact OkAll.pure (by first | rfl | (split <;> rfl) | (repeat (split)) <;> rfl | simp)

theorem initialWalk_tags (wp : S1TTWParams) (va : BitVec 64) (regime : Regime) (ss : SecurityState) :
    OkAll (AArch64_S1InitialTTWState wp va regime ss) TagOK := by
  unfold AArch64_S1InitialTTWState
  repeat (first
    | (refine OkAll.bind' (walkMemAttrs_tags _ _ _) fun m hm => ?_)
    | (refine OkAll.bind fun _ => ?_)
    | dsimp only)
  refine OkAll.pure ?_
  split <;> simp [TagOK, hm]

theorem nextTable64_memattrs (st : TTWState) (s2fs1mro : Bool) (regime : Regime)
    (wp : S1TTWParams) (descriptor : BitVec 64) (d128 : wp.d128 = 0#1) :
    OkAll (AArch64_S1NextWalkStateTable st s2fs1mro regime wp descriptor)
      (fun result => result.memattrs = st.memattrs) := by
  unfold AArch64_S1NextWalkStateTable
  simp only [d128, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, pure_bind]
  iterate 5 (refine OkAll.bind fun _ => ?_)
  refine OkAll.bind' (Q := fun result => result.memattrs = st.memattrs) ?_ ?_
  · apply OkAll.ite
    · exact OkAll.bind fun _ => OkAll.pure rfl
    · exact OkAll.pure rfl
  · intro result same
    iterate 2 (refine OkAll.bind fun _ => ?_)
    exact OkAll.pure (by split <;> exact same)

private abbrev TagTup :=
  Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × BitVec 64 × Bool ×
    FaultRecord × BitVec 2 × TTWState

/-- Leaf hypothesis: every 64-bit EL20 leaf step from these walk parameters is not allocation-tagged. -/
def LeafTags (wp : S1TTWParams) : Prop :=
  ∀ (st : TTWState) (mr : Bool) (ss : SecurityState) (d : BitVec 64),
    OkAll (AArch64_S1NextWalkStateLeaf st mr .Regime_EL20 ss wp d) TagOK

private theorem s1Inner64_tags (base : State) (wp : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (table : FullAddress) (ad : AddressDescriptor) (root : TTWState) (mr : Bool)
    (values : TagTup) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1) (leaf : LeafTags wp)
    (initial : TagOK values.2.2.2.2.2.2.2.2.2) :
    AllE base (fun pair : TagTup => TagOK pair.2.2.2.2.2.2.2.2.2 ∧ True) TagGoal
      (s1_loop0_body wp va .Regime_EL20 acc 64 table ad root mr values) := by
  obtain ⟨aligned, oldAddress, descriptor, oldType, fault, newDesc, s1aarch64, s2fault, skl, ws⟩ := values
  dsimp only at initial
  unfold s1_loop0_body
  dsimp only
  simp only [d128, haft, BitVec.reduceBEq, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind]
  refine AllE.bind (Q := fun _ => True) (AllE.lift (AllS.ofPreserves
    (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType 64 descriptor 0#1 wp.ds wp.tgx ws.level))) ?_
  intro kind _
  refine AllE.bind (Q := fun output => output.2.2.1 = descriptor ∧ TagOK output.2.2.2.2) ?_ ?_
  · cases kind with
    | DescriptorType_Table =>
      refine AllE.bind (AllE.lift (frameValues
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable 64 ws mr .Regime_EL20 wp descriptor)
        (nextTable64_memattrs ws mr .Regime_EL20 wp descriptor d128))) ?_
      intro next same
      have tag : TagOK next := by unfold TagOK at initial ⊢; rw [same]; exact initial
      refine AllE.bind (AllE.lift (AllS.ofPreserves
        (S1WF.ArmFull.Functions.AArch64_TTEntryAddress next.level 0#1 0#2 wp.tgx wp.txsz va next.baseaddress))) ?_
      intro address _
      refine AllE.bind (AllE.lift (AllS.ofPreserves
        (S1WF.ArmFull.Functions.AArch64_OAOutOfRange address.address 0#1 wp.ps wp.tgx))) ?_
      intro rejected _
      refine AllE.bind (Q := fun pair => pair = (fault, descriptor)) ?_ ?_
      · refine AllE.ite ?_ ?_
        · intro _
          refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkAD)) fun _ _ => ?_
          refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkTTW)) fun _ _ => ?_
          refine AllE.bind (Q := fun _ => True) (AllE.map _ (AllE.lift (AllS.ofFrameOk (FrameOk.unkBits 64)))) fun _ _ => ?_
          exact AllE.throw_bind (fun h => nomatch h)
        · intro _
          exact AllE.pure rfl
      · intro pair eq
        subst pair
        exact AllE.pure ⟨rfl, tag⟩
    | DescriptorType_Leaf =>
      refine AllE.bind (AllE.lift (frameValues
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf 64 ws mr .Regime_EL20 acc.ss wp descriptor)
        (leaf ws mr acc.ss descriptor))) ?_
      intro next tag
      exact AllE.pure ⟨rfl, tag⟩
    | DescriptorType_Invalid =>
      refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkAD)) fun _ _ => ?_
      refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkTTW)) fun _ _ => ?_
      refine AllE.bind (Q := fun _ => True) (AllE.map _ (AllE.lift (AllS.ofFrameOk (FrameOk.unkBits 64)))) fun _ _ => ?_
      exact AllE.throw_bind (fun h => nomatch h)
  · rintro ⟨nextAddress, nextFault, updated, skipped, nextWalk⟩ ⟨same, tag⟩
    dsimp only at same tag ⊢
    subst updated
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact AllE.pure ⟨tag, trivial⟩

/-- The 64-bit, HAFT-off CAS loop keeps the walk state non-allocation-tagged; early returns meet `TagGoal`. -/
theorem s1CasLoop64_tags (base : State) (wp : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (descaddr : FullAddress) (walkaddress : AddressDescriptor) (ws : TTWState) (b : Bool) (n : Nat)
    (x0 : Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × BitVec 64 × Bool ×
      FaultRecord × BitVec 2 × TTWState) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1) (leaf : LeafTags wp)
    (inv0 : TagOK x0.2.2.2.2.2.2.2.2.2) :
    AllE base (fun x : Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × BitVec 64 × Bool ×
        FaultRecord × BitVec 2 × TTWState => TagOK x.2.2.2.2.2.2.2.2.2) TagGoal
      (sailUntilFuelM n (s1_loop0_condition 64) x0
        (s1_loop0_body wp va .Regime_EL20 acc 64 descaddr walkaddress ws b)) := by
  refine AllE.mono (AllE.until (J := fun _ => True) n inv0 ?_ ?_) (fun _ h => h.1) (fun _ h => h)
  · intro vals valid
    exact s1Inner64_tags base wp va acc descaddr walkaddress ws b vals d128 haft leaf valid
  · rintro ⟨aligned, a, d, k, f, nd, sa, sf, skl, st⟩
    exact AllE.pure trivial

/-- Outer-loop invariant: the walk state (last component) is not allocation-tagged. -/
def OuterTag {N : Nat}
    (y : Bool × FullAddress × BitVec N × DescriptorType × FaultRecord × Bool × Bool × BitVec 2 ×
      AddressDescriptor × TTWState) : Prop :=
  TagOK y.2.2.2.2.2.2.2.2.2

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


/-- Close a `TagGoal` for a return whose fault record is guarded by `statuscode != Fault_None`. -/
local macro "w_guard" : tactic => `(tactic| (
    simp only [TagGoal, TagOK] at *
    intro hn
    exfalso
    simp only [hn] at *
    simp (config := {decide := true}) at *
    done))

set_option hygiene false in
/-- One head-directed step for an `AllE`/`AllS` goal. -/
local macro "w_step" tlb:ident rme:ident : tactic => `(tactic| first
  | exact trivial
  | (w_xhead Functor.map;
      refine AllE.bind (AllE.mapFst (P := fun x => x = _) (fun _ _ => rfl) (allS_fetch $rme $tlb _ _ _ _ _ _))
          (fun r hv => ?_); rcases r with ⟨r1, r2⟩; dsimp only at hv; subst hv)
  | (w_xhead ArmFull.sailUntilFuelM;
      refine AllE.bind (s1CasLoop64_tags _ _ _ _ _ _ _ _ _ _ d128 haft leaf ?_) (fun y hy => ?_))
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
  | (simp only [TagGoal, TagOK, OuterTag] at *; done)
  | (simp_all only [TagGoal, TagOK, OuterTag, true_and, and_true]; done)
  | w_guard)


/-- One outer walk-loop body keeps the walk state non-allocation-tagged. -/
theorem s1Loop1Body_tags {base : State} (tlb : Register.__tlb_enabled.get base.regs = false)
    (rme : featureAt base.regs .FEAT_RME = false) (wp : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (ws0 : TTWState) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1) (leaf : LeafTags wp)
    (x : Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × Bool × Bool × BitVec 2 ×
      AddressDescriptor × TTWState) (hx : OuterTag x) :
    AllE base (fun y => OuterTag y ∧ True) TagGoal
      (s1_loop1_body wp va .Regime_EL20 acc 64 ws0 x) := by
  obtain ⟨aligned, descaddress, descriptor, desctype, fault, s1a, s2m, skl, waddr, ws⟩ := x
  simp only [OuterTag] at hx
  unfold s1_loop1_body
  repeat' (w_step tlb rme)
  all_goals exact ⟨hy, trivial⟩

set_option hygiene false in
local macro "w_step2" tlb:ident rme:ident : tactic => `(tactic| first
  | (w_xhead ArmFull.sailUntilFuelM;
      refine AllE.bind (AllE.until (I := OuterTag) (J := fun _ => True) _ ?_
          (fun x hx => s1Loop1Body_tags $tlb $rme _ _ _ _ d128 haft leaf x hx) (fun x => ?_)) (fun y hy => ?_);
      all_goals try obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := y)
  | (w_xlift ArmFull.Functions.AArch64_S1InitialTTWState;
      refine AllE.bind (AllE.lift (AllS.ofOkAll (S1WF.ArmFull.Functions.AArch64_S1InitialTTWState _ _ _ _)
          (initialWalk_tags _ _ _ _))) (fun w hw => ?_))
  | (ev_head s1_loop1_condition; unfold s1_loop1_condition)
  | w_step $tlb $rme)

/-- The whole EL20 64-bit stage-1 walk: a fault-free return carries a non-allocation-tagged walk state. -/
theorem s1Walk_tags (base : State) (tlb : Register.__tlb_enabled.get base.regs = false)
    (rme : featureAt base.regs .FEAT_RME = false) (f : FaultRecord) (wp : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1) (leaf : LeafTags wp) :
    AllS base TagGoal (AArch64_S1Walk f wp va .Regime_EL20 acc 64) := by
  rw [show AArch64_S1Walk f wp va .Regime_EL20 acc 64 = _ from funext (s1_source f wp va .Regime_EL20 acc 64)]
  refine AllS.run ?_
  repeat' (w_step2 tlb rme)
  all_goals (try w_guard)
  all_goals (try simp only [TagGoal, TagOK, OuterTag] at *)
  all_goals (try simp_all)

/-- **Leaf attributes of the EL20 64-bit stage-1 walk.** With TLB modelling off, RME off, `d128 = 0`,
`haft = 0`, and leaf steps that never decode allocation-tagged attributes, a fault-free return of the walk
has a walk state whose memory attributes are not allocation-tagged. -/
theorem s1Walk_leaf_untagged (f : FaultRecord) (wp : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (s t : State) (tlb : Register.__tlb_enabled.get s.regs = false)
    (rme : featureAt s.regs .FEAT_RME = false) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1)
    (leaf : ∀ (st : TTWState) (mr : Bool) (ss : SecurityState) (d : BitVec 64),
      OkAll (AArch64_S1NextWalkStateLeaf st mr .Regime_EL20 ss wp d)
        (fun ns => ns.memattrs.tags ≠ .MemTag_AllocationTagged))
    (out : FaultRecord × AddressDescriptor × TTWState × BitVec 64)
    (actual : AArch64_S1Walk f wp va .Regime_EL20 acc 64 s = .ok out t)
    (clean : out.1.statuscode = .Fault_None) :
    out.2.2.1.memattrs.tags ≠ .MemTag_AllocationTagged :=
  (s1Walk_tags s tlb rme f wp va acc d128 haft leaf s rfl out t actual).2 clean


end IsaWitness.Std.UserView.Decode.CacheWalk
