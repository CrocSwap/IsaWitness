/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Devices
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.MPAM
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1TranslateQueries2
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Descriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W4 — Descriptor Fetch/Swap & Scoped Combinators

Reuses `fetchOff_run`, `swapOff_run`, `rmeOffRun`, `tlbOffRun`, `keepsWalkFetch`,
`keepsWalkSwap`, and `S1WF` from `Leak/Walk/Descriptor.lean` to establish
`WalkOff`-scoped single-run register congruence (`WalkScopedE`) for descriptor
fetch/swap and walk access descriptors.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false

/-- `WalkOff` transfers across `WalkRegsEq`. -/
theorem walkOff_transfer {s1 s2 : IsaWitness.Std.State} (h : WalkRegsEq s1.regs s2.regs)
    (off : WalkOff s1) : WalkOff s2 := by
  have htlb : Register.__tlb_enabled.get s2.regs = Register.__tlb_enabled.get s1.regs :=
    (h.bBool .__tlb_enabled rfl).symm
  exact ⟨htlb.trans off.1, (featureAt_congr h.feat.symm .FEAT_RME).trans off.2⟩

/-- Scoped single-run congruence plus scope preservation for `SailME`. -/
def WalkScopedE {ε α : Type} (scope : IsaWitness.Std.State → Prop) (m : SailME ε α) : Prop :=
  WalkCongrOn scope (ExceptT.run m) ∧ KeepsScope scope (ExceptT.run m)

theorem congrToOn {α : Type} {scope : IsaWitness.Std.State → Prop} {m : SailM α}
    (h : WalkCongr m) : WalkCongrOn scope m :=
  ⟨fun s1 s2 t1 a _ hs hr => h.run s1 s2 t1 a trivial hs hr⟩

theorem walkCongrOn_congr {α : Type} {scope : IsaWitness.Std.State → Prop}
    {m n : SailM α}
    (htransfer : ∀ s1 s2, WalkRegsEq s1.regs s2.regs → scope s1 → scope s2)
    (heq : ∀ s, scope s → m s = n s)
    (hn : WalkCongrOn scope n) : WalkCongrOn scope m := by
  refine ⟨fun s1 s2 t1 a hsc hs hr => ?_⟩
  have hsc2 := htransfer s1 s2 hs.1 hsc
  rw [heq s1 hsc] at hr
  rcases hn.run s1 s2 t1 a hsc hs hr with ⟨t2, hr2, hsame⟩
  rw [← heq s2 hsc2] at hr2
  exact ⟨t2, hr2, hsame⟩

theorem walkScopedBindE {ε α β : Type} {scope : IsaWitness.Std.State → Prop}
    {m : SailME ε α} {k : α → SailME ε β}
    (hm : WalkScopedE scope m) (hk : ∀ a, WalkScopedE scope (k a)) :
    WalkScopedE scope (m >>= k) := by
  constructor
  · refine ⟨fun s1 s2 t1 r hsc hs hr => ?_⟩
    change (ExceptT.run m >>= ExceptT.bindCont k) s1 = .ok r t1 at hr
    simp only [Bind.bind, EStateM.bind] at hr
    cases h1 : ExceptT.run m s1 with
    | error e u1 => rw [h1] at hr; cases hr
    | ok a1 u1 =>
      rw [h1] at hr
      rcases hm.1.run s1 s2 u1 a1 hsc hs h1 with ⟨u2, h2, hsame⟩
      have hscu := hm.2 hsc h1
      change ∃ t2, (ExceptT.run m >>= ExceptT.bindCont k) s2 = .ok r t2 ∧ SameNonReg t1 t2
      simp only [Bind.bind, EStateM.bind, h2]
      cases a1 with
      | error err =>
        simp only [ExceptT.bindCont, Pure.pure, EStateM.pure] at hr ⊢
        cases hr
        exact ⟨u2, rfl, hsame⟩
      | ok val =>
        simp only [ExceptT.bindCont] at hr ⊢
        exact (hk val).1.run u1 u2 t1 r hscu hsame hr
  · intro s t r hsc hr
    change (ExceptT.run m >>= ExceptT.bindCont k) s = .ok r t at hr
    simp only [Bind.bind, EStateM.bind] at hr
    cases h1 : ExceptT.run m s with
    | error e u => rw [h1] at hr; cases hr
    | ok a u =>
      rw [h1] at hr
      have hscu := hm.2 hsc h1
      cases a with
      | error err =>
        simp only [ExceptT.bindCont, Pure.pure, EStateM.pure] at hr
        cases hr; exact hscu
      | ok val =>
        simp only [ExceptT.bindCont] at hr
        exact (hk val).2 hscu hr

theorem walkScopedPureE {ε α : Type} {scope : IsaWitness.Std.State → Prop} (x : α) :
    WalkScopedE scope (pure x : SailME ε α) :=
  ⟨congrToOn (congrPure (Except.ok x : Except (Sail.Error exception ⊕ ε) α)),
   fun hsc hr => by cases hr; exact hsc⟩

theorem walkScopedEarlyE {ε α : Type} {scope : IsaWitness.Std.State → Prop} (e : ε) :
    WalkScopedE scope (SailME.throw e : SailME ε α) :=
  ⟨congrToOn (congrPure (Except.error (Sum.inr e) : Except (Sail.Error exception ⊕ ε) α)),
   fun hsc hr => by cases hr; exact hsc⟩

theorem walkScopedMapE {ε α β : Type} {scope : IsaWitness.Std.State → Prop}
    (f : α → β) {m : SailME ε α} (hm : WalkScopedE scope m) :
    WalkScopedE scope (f <$> m) := by
  have heq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α => pure (r.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  constructor
  · refine ⟨fun s1 s2 t1 r hsc hs hr => ?_⟩
    rw [heq] at hr ⊢
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr ⊢
    cases h1 : ExceptT.run m s1 with
    | error e u1 => rw [h1] at hr; cases hr
    | ok a1 u1 =>
      rw [h1] at hr; cases hr
      rcases hm.1.run s1 s2 t1 a1 hsc hs h1 with ⟨u2, h2, hsame⟩
      rw [h2]; exact ⟨u2, rfl, hsame⟩
  · intro s t r hsc hr
    rw [heq] at hr
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
    cases h1 : ExceptT.run m s with
    | error e u => rw [h1] at hr; cases hr
    | ok a u => rw [h1] at hr; cases hr; exact hm.2 hsc h1

theorem walkScopedLiftE {ε α : Type} {scope : IsaWitness.Std.State → Prop} {m : SailM α}
    (hm : WalkCongrOn scope m) (hk : KeepsScope scope m) :
    WalkScopedE scope (liftM m : SailME ε α) := by
  have heq : ExceptT.run (liftM m : SailME ε α) = (m >>= fun a => pure (Except.ok a)) := by
    funext s
    simp only [ExceptT.run, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      Functor.map, EStateM.map, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  constructor
  · refine ⟨fun s1 s2 t1 r hsc hs hr => ?_⟩
    rw [heq] at hr ⊢
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr ⊢
    cases h1 : m s1 with
    | error e u1 => rw [h1] at hr; cases hr
    | ok a1 u1 =>
      rw [h1] at hr; cases hr
      rcases hm.run s1 s2 t1 a1 hsc hs h1 with ⟨u2, h2, hsame⟩
      rw [h2]; exact ⟨u2, rfl, hsame⟩
  · intro s t r hsc hr
    rw [heq] at hr
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
    cases h1 : m s with
    | error e u => rw [h1] at hr; cases hr
    | ok a u => rw [h1] at hr; cases hr; exact hk hsc h1

theorem walkScopedLiftSnapshot {ε α : Type} {m : SailM α}
    (h : WalkCongr m) (frame : Preserves walkSnapshot m) :
    WalkScopedE WalkOff (liftM m : SailME ε α) :=
  walkScopedLiftE (congrToOn h) (fun off actual =>
    off.keep (success_projection walkSnapshot _ frame _ _ _ actual))

theorem walkScopedIteE {ε α : Type} {scope : IsaWitness.Std.State → Prop}
    (p : Prop) [Decidable p] {yes no : SailME ε α}
    (hy : p → WalkScopedE scope yes) (hn : ¬ p → WalkScopedE scope no) :
    WalkScopedE scope (if p then yes else no) := by
  split
  · exact hy ‹_›
  · exact hn ‹_›

theorem walkScopedECongr {ε α : Type} {scope : IsaWitness.Std.State → Prop}
    {m n : SailME ε α}
    (htransfer : ∀ s1 s2, WalkRegsEq s1.regs s2.regs → scope s1 → scope s2)
    (heq : ∀ s, scope s → ExceptT.run m s = ExceptT.run n s)
    (hn : WalkScopedE scope n) : WalkScopedE scope m := by
  refine ⟨walkCongrOn_congr htransfer heq hn.1, ?_⟩
  intro s t r hsc hr
  rw [heq s hsc] at hr
  exact hn.2 hsc hr

theorem walkScopedRmeOffE {ε α : Type} (yes no : SailME ε α) (h : WalkScopedE WalkOff no) :
    WalkScopedE WalkOff (do if ← liftM (HaveRME ()) then yes else no) := by
  refine walkScopedECongr (n := no) (fun _ _ => walkOff_transfer) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, rmeOffRun off,
    Bool.false_eq_true, ite_false]

theorem walkScopedTlbOffE {ε α : Type} (yes no : SailME ε α) (h : WalkScopedE WalkOff no) :
    WalkScopedE WalkOff
      (do if ← liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) then yes else no) := by
  refine walkScopedECongr (n := no) (fun _ _ => walkOff_transfer) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off,
    Bool.false_eq_true, ite_false]

theorem walkScopedRunE {α : Type} {scope : IsaWitness.Std.State → Prop} {m : SailME α α}
    (hm : WalkScopedE scope m) : WalkCongrOn scope (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run PreSail.PreSailME.run
  refine ⟨fun s1 s2 t1 a hsc hs hr => ?_⟩
  simp only [Bind.bind, EStateM.bind] at hr ⊢
  cases h1 : ExceptT.run m s1 with
  | error e u1 => rw [h1] at hr; cases hr
  | ok r1 u1 =>
    rw [h1] at hr
    rcases hm.1.run s1 s2 u1 r1 hsc hs h1 with ⟨u2, h2, hsame⟩
    rw [h2]
    cases r1 with
    | ok v =>
      simp only [Pure.pure, EStateM.pure] at hr ⊢
      cases hr; exact ⟨u2, rfl, hsame⟩
    | error err =>
      cases err with
      | inl e => simp only [throw] at hr; cases hr
      | inr v =>
        simp only [Pure.pure, EStateM.pure] at hr ⊢
        cases hr; exact ⟨u2, rfl, hsame⟩

theorem congrFetchDescriptor (ee : BitVec 1) (wa : AddressDescriptor) (acc : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (ti : TranslationInfo)
    (gic : WalkCongr (CreateAccDescGPR .MemOp_LOAD false true false)) :
    WalkCongrOn WalkOff (FetchDescriptor ee wa acc fault n ti) := by
  refine walkCongrOn_congr (fun _ _ => walkOff_transfer)
    (fetchOff_run ee wa acc fault n ti) (congrToOn ?_)
  unfold fetchOff
  refine congrBind (congrAssert _ _) fun _ => ?_
  refine congrBind (congrOccLabel _) fun _ => ?_
  refine congrBind (congrOccLabel _) fun _ => ?_
  refine congrBind (congrPhysMemReadWithDevices wa _ acc (some ti) gic) fun _ => ?_
  exact congrPure _

theorem congrSwapTableDescriptor {n : Nat} (f : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (acc : AccessDescriptor) (wa : AddressDescriptor) (ti : TranslationInfo)
    (gic : WalkCongr (CreateAccDescGPR .MemOp_LOAD false true false)) :
    WalkCongrOn WalkOff (AArch64_MemSwapTableDesc f old new ee acc wa ti) := by
  refine walkCongrOn_congr (fun _ _ => walkOff_transfer)
    (swapOff_run f old new ee acc wa ti) (congrToOn ?_)
  unfold swapOff
  refine congrBind (congrOccLabel _) fun _ => ?_
  refine congrBind (congrOccLabel _) fun _ => ?_
  refine congrBind (congrOccLabel _) fun _ => ?_
  refine congrBind (congrOccLabel _) fun _ => ?_
  refine congrBind (congrPhysMemReadWithDevices wa _ acc (some ti) gic) fun _ => ?_
  dsimp only
  repeat first
  | exact congrBind (congrPhysMemWriteWithDevices wa _ acc (some ti) _) (fun _ => congrPure _)
  | exact congrPure _
  | split

theorem congrGicDescriptor : WalkCongr (CreateAccDescGPR .MemOp_LOAD false true false) :=
  congrGicDescriptorFromQueries WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL
    WalkCongrLeaf.genMpamGpr

theorem walkCongrFetchDescriptor (ee : BitVec 1) (address : AddressDescriptor)
    (access : AccessDescriptor) (fault : FaultRecord) (n : Nat) (info : TranslationInfo) :
    WalkCongrOn WalkOff (FetchDescriptor ee address access fault n info) :=
  congrFetchDescriptor ee address access fault n info congrGicDescriptor

theorem walkCongrSwapDescriptor {bits : Nat} (fault : FaultRecord) (old new : BitVec bits)
    (ee : BitVec 1) (access : AccessDescriptor) (address : AddressDescriptor)
    (info : TranslationInfo) :
    WalkCongrOn WalkOff (AArch64_MemSwapTableDesc fault old new ee access address info) :=
  congrSwapTableDescriptor fault old new ee access address info congrGicDescriptor

theorem walkScopedFetchE {ε : Type} (ee : BitVec 1) (address : AddressDescriptor)
    (access : AccessDescriptor) (fault : FaultRecord) (n : Nat) (info : TranslationInfo) :
    WalkScopedE WalkOff
      (liftM (FetchDescriptor ee address access fault n info) :
        SailME ε (FaultRecord × BitVec n)) :=
  walkScopedLiftE (walkCongrFetchDescriptor ee address access fault n info)
    (keepsWalkFetch ee address access fault n info)

theorem walkScopedSwapE {ε : Type} {n : Nat} (fault : FaultRecord) (old new : BitVec n)
    (ee : BitVec 1) (access : AccessDescriptor) (address : AddressDescriptor)
    (info : TranslationInfo) :
    WalkScopedE WalkOff
      (liftM (AArch64_MemSwapTableDesc fault old new ee access address info) :
        SailME ε (FaultRecord × BitVec n)) :=
  walkScopedLiftE (walkCongrSwapDescriptor fault old new ee access address info)
    (keepsWalkSwap fault old new ee access address info)

theorem congrNewWalkDescriptor : WalkCongr (NewAccDesc .AccessType_TTW) := by
  refine congrNewDescriptorFromQueries _ WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL ?_
  change WalkCongr (GenMPAMcurEL .AccessType_GPR)
  exact congrCurrentMPAM _ WalkCongrLeaf.genMpamGpr

theorem congrWalkAccessDescriptor (top : Bool) (range : VARange) (access : AccessDescriptor) :
    WalkCongr (CreateAccDescS1TTW top range access) := by
  unfold CreateAccDescS1TTW
  exact congrBind congrNewWalkDescriptor (fun _ => congrPure _)

theorem congrUpdateAccessDescriptor (access : AccessDescriptor) :
    WalkCongr (CreateAccDescTTEUpdate access) := by
  unfold CreateAccDescTTEUpdate
  exact congrBind congrNewWalkDescriptor (fun _ => congrPure _)

theorem walkScopedWalkAccessDescriptor {ε : Type} (top : Bool) (range : VARange)
    (access : AccessDescriptor) :
    WalkScopedE WalkOff
      (liftM (CreateAccDescS1TTW top range access) : SailME ε AccessDescriptor) :=
  walkScopedLiftE (congrToOn (congrWalkAccessDescriptor top range access))
    (fun h ran => h.keep (success_projection walkSnapshot _
      (S1WF.ArmFull.Functions.CreateAccDescS1TTW top range access) _ _ _ ran))

theorem walkScopedUpdateAccessDescriptor {ε : Type} (access : AccessDescriptor) :
    WalkScopedE WalkOff (liftM (CreateAccDescTTEUpdate access) : SailME ε AccessDescriptor) :=
  walkScopedLiftE (congrToOn (congrUpdateAccessDescriptor access))
    (fun h ran => h.keep (success_projection walkSnapshot _
      (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate access) _ _ _ ran))

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
