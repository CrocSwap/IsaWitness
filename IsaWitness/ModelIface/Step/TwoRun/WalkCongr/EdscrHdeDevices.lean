/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeLeavesB
import IsaWitness.ModelIface.Arch.Interface.Defs.Census.C27bSelect
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# `WalkCongr.EdscrHdeDevices`: `EdscrHdeIndep` for devices, leaf attributes, and descriptors

Add-only replay of `WalkCongr/{Devices,LeafAttributes,Descriptor}` under `EdscrHdeIndep`
and `EdscrHdeIndepOn WalkOff`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Census IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

/-! ## Device hooks & `PhysMemRead`/`PhysMemWrite` -/

theorem ehSpeStart : EdscrHdeIndep (SPEStartCounter SPECounterPosTranslationLatency) := by
  unfold SPEStartCounter; eh_step

theorem ehSpeStop : EdscrHdeIndep (SPEStopCounter SPECounterPosTranslationLatency) := by
  unfold SPEStopCounter; eh_step

theorem ehClearActiveInterrupt (id : BitVec 32) :
    EdscrHdeIndep (__GIC_ClearActiveInterrupt id) := by
  unfold __GIC_ClearActiveInterrupt
  refine ehBind (ehRegRead Register.__GIC_Active (fun _ _ => rfl)) fun active => ?_
  cases active with
  | none => exact ehPure ()
  | some prior =>
    change EdscrHdeIndep (if (__GIC_InterruptID prior == id) = true then
      ArmFull.writeReg Register.__GIC_Active none else pure ())
    split
    · exact ehRegWrite Register.__GIC_Active none (fun _ _ => rfl) (fun _ => rfl)
    · exact ehPure ()

theorem ehWriteGic (offset : BitVec 16) (data : BitVec 32) :
    EdscrHdeIndep (__WriteGIC offset data) := by
  unfold __WriteGIC
  split <;> first
  | exact ehPure _
  | exact ehClearActiveInterrupt _
  | exact ehRegWrite Register.GICC_CTLR data
      (fun v regs => by
        cases regs; simp only [Register.GICC_CTLR, Register._EDSCR, Regs.ref_BitVec_32]
        congr 1; funext k; simp only [RegMap.set]
        by_cases h1 : k = .GICC_CTLR <;> by_cases h2 : k = ._EDSCR <;> simp_all)
      (fun regs => by simp [Register.GICC_CTLR, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set])

theorem ehAcknowledgeInterrupt : EdscrHdeIndep (__GIC_AcknowledgeInterrupt ()) := by
  unfold __GIC_AcknowledgeInterrupt
  refine ehBind (ehRegRead Register.__GIC_Pending (fun _ _ => rfl)) fun pending => ?_
  cases pending with
  | none => exact ehPure _
  | some intid =>
    refine ehBind (ehRegWrite Register.__GIC_Pending none (fun _ _ => rfl) (fun _ => rfl))
      fun _ => ?_
    exact ehBind (ehRegWrite Register.__GIC_Active (some intid) (fun _ _ => rfl) (fun _ => rfl))
      fun _ => ehPure _

theorem ehGicReadRam (offset : BitVec 16) : EdscrHdeIndep (gic_read_ram offset) := by
  unfold gic_read_ram
  refine ehBind (EdscrHdeLeaf.ArmFull.Functions.CreateAccDescGPR .MemOp_LOAD false true false)
    fun acc => ?_
  let pa := Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56
  let req := read_request acc none 4 (Sail.BitVec.zeroExtend pa 64) pa
  refine ehBind (m := (PreSail.sail_mem_read req : SailM _)) (ehMemRead req) fun o => ?_
  cases o with
  | Ok value => exact ehPure value.1
  | Err _ => exact ehBind (ehAssert false _) fun _ => ehThrow .Exit

theorem ehReadGic (offset : BitVec 16) : EdscrHdeIndep (__ReadGIC offset) := by
  unfold __ReadGIC
  split <;> first
  | exact ehPure _
  | exact ehBind (ehGicReadRam 0x1C04#16) (fun _ => ehGicReadRam 0x1C04#16)
  | exact ehBind ehAcknowledgeInterrupt (fun _ => ehPure _)
  | exact ehBind (ehRegRead Register.GICC_CTLR
      (fun _ _ => by simp [Register.GICC_CTLR, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set]))
      (fun _ => ehRegRead Register.GICC_CTLR
        (fun _ _ => by simp [Register.GICC_CTLR, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set]))

theorem ehPhysMemRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) : EdscrHdeIndep (PhysMemRead ad n acc ti) := by
  unfold PhysMemRead; dsimp only
  split
  · exact ehBind (ehReadGic _) (fun _ => ehPure _)
  · split
    · exact ehPure _
    · exact ehBind (m := (PreSail.sail_mem_read
        (read_request acc ti n ad.vaddress ad.paddress.address) : SailM _))
        (ehMemRead _) (fun _ => ehPure _)

theorem ehPhysMemWrite (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (value : BitVec (8 * n)) :
    EdscrHdeIndep (PhysMemWrite ad n acc ti value) := by
  unfold PhysMemWrite; dsimp only
  split
  · exact ehBind (ehWriteGic _ _) (fun _ => ehPure _)
  · split
    · exact ehPure _
    · exact ehBind (m := (PreSail.sail_mem_write
        (write_request acc ti n ad.vaddress ad.paddress.address
          (Sail.BitVec.castWidth value)) : SailM _))
        (ehMemWrite _) (fun _ => ehPure _)

/-! ## `IntRange.forIn` & `C27bMAIR` / `AArch64_S1NextWalkStateLeaf` -/

private theorem ehIntLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, EdscrHdeIndep (body i h v)) (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    EdscrHdeIndep (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact ehBind (hb idx mem v) fun
      | .done a => ehPure a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact ehPure v

private theorem ehIntLoopE {ε β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ε (ForInStep β))
    (hb : ∀ i h v, EdscrHdeIndepE (body i h v)) (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    EdscrHdeIndepE (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact ehBindE (hb idx mem v) fun
      | .done a => ehPureE a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact ehPureE v

theorem ehIntForIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, EdscrHdeIndep (body i v)) :
    EdscrHdeIndep (forIn range init body) :=
  ehIntLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

theorem ehIntForInE {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, EdscrHdeIndepE (body i v)) :
    EdscrHdeIndepE (forIn range init body) :=
  ehIntLoopE range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Census IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

theorem EdscrHdeLeaf.ArmFull.Functions.C27bSelect (allowed : BitVec 256) :
    EdscrHdeIndep (C27bSelect allowed) := by
  rw [modelSelector_eq]
  apply ehRunE
  unfold modelSelector
  simp only [pure_bind]
  refine ehBindE (ehIntForInE _ _ _ (fun _ _ => ehPureE _)) fun size => ?_
  refine ehBindE (ehLiftE (ehAssert _ _)) fun _ => ?_
  refine ehBindE (ehLiftE (ehOccLabel _)) fun label => ?_
  refine ehBindE (ehMapE _ (ehLiftE (ehRange label _ _))) fun rank => ?_
  refine ehBindE (ehIntForInE _ _ _ ?_) fun _ => ?_
  · intro idx rest
    rw [modelSelectStep_eq]
    unfold selectStep
    split
    · split
      · exact ehEarly _
      · exact ehPureE _
    · exact ehPureE _
  · exact ehBindE (ehLiftE
      (by unfold _root_.ArmFull.Functions.Unreachable; eh_step))
      (fun _ => ehPureE _)

theorem EdscrHdeLeaf.ArmFull.Functions.C27bMAIR (s1aarch64 : Bool) :
    EdscrHdeIndep (_root_.ArmFull.Functions.C27bMAIR s1aarch64) := by
  unfold _root_.ArmFull.Functions.C27bMAIR
  simp only [bind_pure, pure_bind]
  refine ehBind (ehIntForIn _ _ _ ?_) fun allowed => ?_
  · intro idx allowed
    refine ehBind (EdscrHdeLeaf.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _) fun _ => ?_
    eh_step
  · exact ehBind (EdscrHdeLeaf.ArmFull.Functions.C27bSelect allowed) (fun _ => ehPure _)

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 30 by eh_step

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr

/-! ## Scoped (`EdscrHdeIndepOn` + `KeepsScope`) combinators and Descriptor lemmas -/

theorem walkOff_edscrHdeEq {s1 s2 : State} (hs : EdscrHdeEq s1 s2) (h : WalkOff s1) :
    WalkOff s2 := by
  have hreg : s2.regs = Register._EDSCR.set (Register._EDSCR.get s2.regs) s1.regs :=
    congrArg SequentialState.regs hs.1
  exact ⟨by rw [hreg]; exact h.1, by rw [hreg]; exact h.2⟩

theorem edscrHdeIndepOn_congr {scope : State → Prop} {α : Type} {a b : SailM α}
    (htransfer : ∀ s1 s2, EdscrHdeEq s1 s2 → scope s1 → scope s2)
    (heq : ∀ s, scope s → a s = b s) (hb : EdscrHdeIndepOn scope b) :
    EdscrHdeIndepOn scope a :=
  ⟨fun s1 s2 v t1 hsc hs hr => by
    rw [heq s1 hsc] at hr
    obtain ⟨t2, h2, hst⟩ := hb.run s1 s2 v t1 hsc hs hr
    exact ⟨t2, by rw [heq s2 (htransfer s1 s2 hs hsc)]; exact h2, hst⟩⟩

structure EhScoped (scope : State → Prop) {α : Type} (m : SailM α) : Prop where
  indep : EdscrHdeIndepOn scope m
  keeps : KeepsScope scope m

def EhScopedE (scope : State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  EhScoped scope (ExceptT.run m)

theorem ehScopedPure {scope : State → Prop} {α : Type} (a : α) :
    EhScoped scope (pure a : SailM α) :=
  ⟨ehToOn (ehPure a), fun _ h => by cases h; assumption⟩

theorem ehScopedPureE {scope : State → Prop} {ε α : Type} (a : α) :
    EhScopedE scope (pure a : SailME ε α) :=
  ehScopedPure (Except.ok a)

theorem ehScopedEarly {scope : State → Prop} {ε α : Type} (e : ε) :
    EhScopedE scope (ArmFull.SailME.throw e : SailME ε α) :=
  ehScopedPure (Except.error (.inr e : Sail.Error exception ⊕ ε))

theorem ehScopedLiftE {scope : State → Prop} {ε α : Type} {m : SailM α}
    (hm : EdscrHdeIndepOn scope m) (hk : KeepsScope scope m) :
    EhScopedE scope (liftM m : SailME ε α) := by
  have eq : ExceptT.run (liftM m : SailME ε α) = (m >>= fun a => pure (Except.ok a)) := by
    funext s
    simp only [ExceptT.run, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      Functor.map, EStateM.map, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  change EhScoped scope (ExceptT.run (liftM m : SailME ε α))
  rw [eq]
  exact ⟨ehBindOn hm hk (fun _ => ehToOn (ehPure _)),
    fun hsc hr => by obtain ⟨_, _, h1, h2⟩ := bind_success _ _ hr; cases h2; exact hk hsc h1⟩

theorem ehScopedBind {scope : State → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : EhScoped scope m) (hk : ∀ a, EhScoped scope (k a)) : EhScoped scope (m >>= k) :=
  ⟨ehBindOn hm.indep hm.keeps (fun a => (hk a).indep),
   fun hsc hr => by
     obtain ⟨a, u, h1, h2⟩ := bind_success m k hr
     exact (hk a).keeps (hm.keeps hsc h1) h2⟩

theorem ehScopedBindE {scope : State → Prop} {ε α β : Type} {m : SailME ε α}
    {k : α → SailME ε β} (hm : EhScopedE scope m) (hk : ∀ a, EhScopedE scope (k a)) :
    EhScopedE scope (m >>= k) := by
  change EhScoped scope (ExceptT.run m >>= ExceptT.bindCont k)
  refine ehScopedBind hm fun r => ?_
  cases r with
  | error e => exact ehScopedPure (Except.error e)
  | ok a => exact hk a

theorem ehScopedRunE {scope : State → Prop} {α : Type} {m : SailME α α}
    (hm : EhScopedE scope m) : EhScoped scope (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  refine ehScopedBind hm fun r => ?_
  cases r with
  | ok a => exact ehScopedPure a
  | error e =>
    cases e with
    | inl err => exact ⟨ehToOn (ehThrow err), fun _ hr => by cases hr⟩
    | inr a => exact ehScopedPure a

theorem ehScopedIteE {scope : State → Prop} {ε α : Type} (p : Prop) [Decidable p]
    {a b : SailME ε α} (ha : p → EhScopedE scope a) (hb : ¬p → EhScopedE scope b) :
    EhScopedE scope (if p then a else b) := by
  by_cases h : p <;> simp [h, ha, hb]

theorem ehFetchDescriptor (ee : BitVec 1) (wa : AddressDescriptor) (acc : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (ti : TranslationInfo) :
    EdscrHdeIndepOn WalkOff (FetchDescriptor ee wa acc fault n ti) := by
  refine edscrHdeIndepOn_congr (fun _ _ => walkOff_edscrHdeEq)
    (fetchOff_run ee wa acc fault n ti) (ehToOn ?_)
  unfold fetchOff
  refine ehBind (ehAssert _ _) fun _ => ?_
  refine ehBind (ehOccLabel _) fun _ => ?_
  refine ehBind (ehOccLabel _) fun _ => ?_
  refine ehBind (ehPhysMemRead wa _ acc (some ti)) fun _ => ehPure _

theorem ehSwapTableDescriptor {n : Nat} (f : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (acc : AccessDescriptor) (wa : AddressDescriptor) (ti : TranslationInfo) :
    EdscrHdeIndepOn WalkOff (AArch64_MemSwapTableDesc f old new ee acc wa ti) := by
  refine edscrHdeIndepOn_congr (fun _ _ => walkOff_edscrHdeEq)
    (swapOff_run f old new ee acc wa ti) (ehToOn ?_)
  unfold swapOff
  refine ehBind (ehOccLabel _) fun _ => ?_
  refine ehBind (ehOccLabel _) fun _ => ?_
  refine ehBind (ehOccLabel _) fun _ => ?_
  refine ehBind (ehOccLabel _) fun _ => ?_
  refine ehBind (ehPhysMemRead wa _ acc (some ti)) fun _ => ?_
  dsimp only
  repeat first
  | exact ehBind (ehPhysMemWrite wa _ acc (some ti) _) (fun _ => ehPure _)
  | exact ehPure _
  | split

theorem ehScopedFetchE {ε : Type} (ee : BitVec 1) (address : AddressDescriptor)
    (access : AccessDescriptor) (fault : FaultRecord) (n : Nat) (info : TranslationInfo) :
    EhScopedE WalkOff
      (liftM (FetchDescriptor ee address access fault n info) :
        SailME ε (FaultRecord × BitVec n)) :=
  ehScopedLiftE (ehFetchDescriptor ee address access fault n info)
    (keepsWalkFetch ee address access fault n info)

theorem ehScopedSwapE {ε : Type} {n : Nat} (fault : FaultRecord) (old new : BitVec n)
    (ee : BitVec 1) (access : AccessDescriptor) (address : AddressDescriptor)
    (info : TranslationInfo) :
    EhScopedE WalkOff
      (liftM (AArch64_MemSwapTableDesc fault old new ee access address info) :
        SailME ε (FaultRecord × BitVec n)) :=
  ehScopedLiftE (ehSwapTableDescriptor fault old new ee access address info)
    (keepsWalkSwap fault old new ee access address info)

theorem ehWalkAccessDescriptor (top : Bool) (range : VARange) (access : AccessDescriptor) :
    EdscrHdeIndep (CreateAccDescS1TTW top range access) := by
  unfold CreateAccDescS1TTW
  exact ehBind (EdscrHdeLeaf.ArmFull.Functions.NewAccDesc .AccessType_TTW) (fun _ => ehPure _)

theorem ehUpdateAccessDescriptor (access : AccessDescriptor) :
    EdscrHdeIndep (CreateAccDescTTEUpdate access) := by
  unfold CreateAccDescTTEUpdate
  exact ehBind (EdscrHdeLeaf.ArmFull.Functions.NewAccDesc .AccessType_TTW) (fun _ => ehPure _)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
