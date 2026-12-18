/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.L6FetchPayload
public import IsaWitness.ModelIface.Step.Export.L6FetchRead
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hStore : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]

variable [align : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]

include align in
private theorem sameBlock (va : BitVec 64) (al : va.toNat % 4 = 0) (s : State) :
    AllInAlignedQuantity va 4 16 s = .ok true s := by
  have endAddr : Sail.BitVec.subInt (Sail.BitVec.addInt va 4) 1 = va + 3 := by
    simp only [Sail.BitVec.subInt,Sail.BitVec.addInt,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have block : Align_bits (va + 3) 16 = Align_bits va 16 := by
    apply BitVec.eq_of_toNat_eq
    refine (align.alignBits_toNat_n (va + 3) 16 (by decide)).trans
      (Eq.trans ?_ (align.alignBits_toNat_n va 16 (by decide)).symm)
    have b := va.isLt
    rw [BitVec.toNat_add,show (3 : BitVec 64).toNat = 3 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  unfold AllInAlignedQuantity
  rw [endAddr,block]
  simp [ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

private theorem liftPost {α β : Type} (g : α → β) {m : SailM α} {s : State}
    {P : β → State → Prop} (run : Runs m s (fun x t => P (g x) t)) :
    Runs (g <$> m) s P := by
  obtain ⟨a,t,r,p⟩ := run
  exact ⟨g a,t,by simp only [Functor.map,EStateM.map,r],p⟩

private theorem feat (f : Feature) : FrameOk (IsFeatureImplemented f) :=
  fun s => ⟨_,s,feature_run f s,Frame.refl s⟩

include align hStore in
theorem singleReadLog {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (al : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (tx : acc.transactional = false)
    (cut : ∀ u, Frame s u →
      ∃ d t, AArch64_TranslateAddress va acc true 4 u = .ok d t ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get t.regs = false ∧
        ReadLog u t ∧ ∀ v, Frame t v → Runs (PhysMemRead d 4 acc none) v (fun r z =>
          r.1 = CreatePhysMemRetStatus Fault.Fault_None ∧ z.regs.PSTATE.IL = 0#1 ∧ ReadLog v z)) :
    Runs (AArch64_MemSingle_read va 4 acc true) s
      (fun _ t => t.regs.PSTATE.IL = 0#1 ∧ ReadLog s t) := by
  unfold AArch64_MemSingle_read AArch64_MemSingle_read__1
  refine liftPost _ (Runs.bind (Runs.assert (by decide) ?_))
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1631) fun l _ h => ?_))
  refine liftPost _ (Runs.frameOk (FrameOk.undefBvAt l _) fun _ _ q => ?_)
  refine Runs.bind (Runs.frameOk (feat .FEAT_LSE2) fun _ v r => ?_)
  have f := (h.trans q).trans r
  refine Runs.ite
    (fun _ => Runs.bind (Runs.bind ⟨true,v,sameBlock va al v,Runs.assert rfl ?_⟩))
    (fun _ => Runs.bind (Runs.assert (hStore.isAligned1_of va 4 (by decide) al) ?_))
  all_goals
    refine Runs.bind (Runs.bind (Runs.frameOk (feat .FEAT_MTE2) fun _ u j => ?_))
    obtain ⟨d,t,run,nf,idle,log,phys⟩ := cut u (f.trans j)
    refine Runs.pure ?_
    simp only [tag,Bool.and_false,Bool.false_eq_true,ite_false]
    refine Runs.bind (Runs.pure (Runs.bind ⟨d,t,run,?_⟩))
    have good : IsFault d = false := by rw [IsFault,nf]; rfl
    simp only [good,Bool.false_eq_true,ite_false]
    refine Runs.bind (Runs.frameOk (feat .FEAT_TME) fun _ _ ht => ?_)
    refine Runs.ite (fun _ => ?_) (fun _ => ?_)
  all_goals
    try simp only [tx,Bool.false_eq_true,ite_false,pure_bind]
    try dsimp only
  all_goals
    refine Runs.bind (Runs.bind (Runs.frameOk (feat .FEAT_MTE2) fun _ z hm => ?_))
    have fr := ht.trans hm
    refine Runs.pure ?_
    simp only [tag,Bool.and_false,Bool.false_eq_true,ite_false]
    have off : Register.SPESampleInFlight.get z.regs = false := by rw [fr.1,idle]
    refine Runs.bind ⟨false,z,?_,?_⟩
    · change EStateM.Result.ok (Register.SPESampleInFlight.get z.regs) z = _
      rw [off]
    simp only [Bool.false_eq_true,ite_false]
    refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1632) fun l _ o => ?_))
    refine Runs.frameOk (FrameOk.undefBool l) fun _ _ b => ?_
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_false,pure_bind,ite_self]
    refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1633) fun k _ a => ?_))
    refine Runs.frameOk (FrameOk.ofQuiet (Quiet.physMemRetStatus k)) fun _ y qy => ?_
    have fy := (fr.trans (o.trans b)).trans (a.trans qy)
    obtain ⟨⟨st,val⟩,fin,rd,status,il,last⟩ := phys y fy
    change st = _ at status
    subst st
    refine Runs.bind (liftPost _ ⟨_,fin,rd,?_⟩)
    · dsimp only
      have ok : IsFault__2 (CreatePhysMemRetStatus Fault.Fault_None) = false := rfl
      simp only [ok,Bool.false_eq_true,ite_false]
      exact Runs.pure ⟨il,(ReadLog.eq (f.trans j).2.2.1).trans
        (log.trans ((ReadLog.eq fy.2.2.1).trans last))⟩
end IsaWitness.Std.Leak.FetchND.V3
