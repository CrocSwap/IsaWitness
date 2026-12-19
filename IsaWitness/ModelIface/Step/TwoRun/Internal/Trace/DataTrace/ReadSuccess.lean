/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AbortNoOk
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false


variable [IsaWitness.ModelIface.Step.StepFacts]
open IsaWitness.Std.Regime
private theorem faultNoRead (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (aligned pair : Bool) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n st = .ok ad u ∧ IsFault ad = true)
    (v : BitVec (n * 8)) (last : State) :
    AArch64_MemSingle_read__1 va n acc aligned pair s ≠ .ok v last := by
  let taken (result : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    result ≠ .ok v last
  change taken (AArch64_MemSingle_read__1 va n acc aligned pair s)
  unfold AArch64_MemSingle_read__1
  have sizeOk : ArmFull.assert ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS sizeOk]
  refine StepFetch.result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1631)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
      (fun _ _ frame => frame)) fun _ t frame => ?_
  have lseOn : HaveLSE2Ext () t = .ok true t := by
    rw [HaveLSE2Ext, feature_run, frame.1, lse]
  rw [bind_okS lseOn]
  simp only [ite_true]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQuantity : AllInAlignedQuantity va n 16 t = .ok true t := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ t = .ok () t by
      rw [n16]; rfl)]
    exact congrArg (fun result => EStateM.Result.ok result t) quantity
  refine StepFetch.result_after_ok (P := taken)
    (Runs.bind ⟨true, t, inQuantity, Runs.assert rfl rfl⟩ :
      Runs (do
        let valid ← AllInAlignedQuantity va n 16
        ArmFull.assert valid "sail-inputs/03-v8_base.sail:27991.54-27991.55") t
        (fun _ u => u = t)) fun _ u stateEq => ?_
  subst u
  have tagQuery : (do
      let enabled ← HaveMTE2Ext ()
      pure (enabled && acc.tagchecked) : SailM Bool) t = .ok false t := by
    have off : HaveMTE2Ext () t = .ok false t := by
      rw [HaveMTE2Ext, feature_run, frame.1, mte]
    rw [bind_okS off]
    simp only [Bool.false_and]
    rfl
  refine StepFetch.result_after_ok (P := taken)
    (⟨false, t, tagQuery, rfl, rfl⟩ :
      Runs (do let enabled ← HaveMTE2Ext (); pure (enabled && acc.tagchecked)) t
        (fun value u => value = false ∧ u = t)) fun value u post => ?_
  obtain ⟨rfl, stateEq⟩ := post
  subst u
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  obtain ⟨ad, u, completed, fault⟩ := translateFault t frame
  rw [bind_okS completed]
  simp only [fault, ite_true]
  intro h
  obtain ⟨_, _, hab, _⟩ := bind_ok_elim h
  exact abort_noOk _ _ _ _ _ hab

theorem readPostOfSuccess {s t : State} {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    {acc : AccessDescriptor} {c : Cfg} {aligned pair : Bool} (scope : InScope s va acc c)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (data : DataLoadAcc acc) (hp : pair = true → n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
      ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n v t := by
  have nf : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with h | h <;> rw [h] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va nf with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · suffices Runs (AArch64_MemSingle_read__1 va n acc aligned pair) s
        (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) by
      obtain ⟨_, _, ok, post⟩ := this
      rw [hr] at ok
      cases ok
      exact post
    refine readSingleChunk_run aligned pair scope data memory width hp quantity ?_ ordered
    intro selected hmem
    rw [singleton, List.mem_singleton] at hmem
    subst selected
    exact ⟨pa, attrs, ng, gp, outcome,
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) _ _ _ _ outcome⟩
  · exfalso
    refine faultNoRead s va n acc aligned pair width quantity memory.lse2 memory.noMTE2 ?_ v t hr
    intro cut frame
    have scopeCut := inScope_same_regs_mem scope frame.1 frame.2.1
    obtain ⟨ad, u, translated, alt, member, _, agrees, _⟩ :=
      Exception.translateAddress_with_fault_shape scopeCut aligned n
    have bytes : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
    obtain ⟨kind, level, outcome⟩ := faults alt (by simpa only [bytes] using member)
    rw [outcome] at agrees
    simp only [Agrees] at agrees
    refine ⟨ad, u, translated, ?_⟩
    rw [IsFault, agrees.2.1]
    cases kind <;> rfl

end IsaWitness.Std.Leak.TypedMem
