/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Proof.FetchPhysical
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

-- CORE: connect aligned instruction reads to translation and the model's physical memory.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

private theorem alignBits_toNat (x : BitVec 64) (n : Nat) :
    (Align_bits x (Int.ofNat n)).toNat = x.toNat / n * n := by
  have fdiv : fdiv_int (Int.ofNat x.toNat) (Int.ofNat n) =
      Int.ofNat (x.toNat / n) := by
    have nx : ¬ (x.toNat : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    have nn : ¬ (n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    simp [fdiv_int, nx, nn, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
  have below : x.toNat / n * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
  unfold Align_bits Align_int
  rw [show Sail.BitVec.toNatInt x = Int.ofNat x.toNat from rfl, fdiv]
  change (Sail.BitVec.castWidth (Slice_int (Int.ofNat (x.toNat / n * n)) 0 64) : BitVec 64).toNat =
      _
  simp only [Slice_int]
  rw [castWidth_toNat _ rfl, castWidth_toNat _ rfl]
  have below65 : x.toNat / n * n < 2 ^ 65 := Nat.lt_trans below (by decide)
  simp only [get_slice_int, show Int.toNatChecked 0 = 0 by decide, BitVec.extractLsb'_toNat,
             Nat.shiftRight_zero]
  change (BitVec.ofInt 65 ((x.toNat / n * n : Nat) : Int)).toNat % 2 ^ 64 = _
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt below65,
             Nat.mod_eq_of_lt below]

private theorem aligned4_ok (va : BitVec 64) (ha : va.toNat % 4 = 0) :
    IsAligned__1 va 4 = true := by
  unfold IsAligned__1
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change va.toNat = (Align_bits va (Int.ofNat 4)).toNat
  rw [alignBits_toNat va 4]
  omega

private theorem within16_ok (va : BitVec 64) (ha : va.toNat % 4 = 0) (s : State) :
    AllInAlignedQuantity va 4 16 s = .ok true s := by
  have bound := va.isLt
  have endByte : (Sail.BitVec.subInt (Sail.BitVec.addInt va 4) 1).toNat = va.toNat + 3 := by
    simp only [Sail.BitVec.subInt, Sail.BitVec.addInt]
    have equal : va + BitVec.ofInt 64 4 - BitVec.ofInt 64 1 = va + 3 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [equal]
    simp only [BitVec.toNat_add, show (3 : BitVec 64).toNat = 3 from rfl, Nat.reducePow]
    simp only [Nat.reducePow] at bound
    exact Nat.mod_eq_of_lt (by omega)
  have alignedEnd : Align_bits (Sail.BitVec.subInt (Sail.BitVec.addInt va 4) 1) 16 = Align_bits va
      16 :=
    by
    apply BitVec.eq_of_toNat_eq
    change (Align_bits _ (Int.ofNat 16)).toNat = (Align_bits va (Int.ofNat 16)).toNat
    rw [alignBits_toNat _ 16, alignBits_toNat _ 16, endByte]
    omega
  unfold AllInAlignedQuantity
  rw [alignedEnd]
  simp [ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

private theorem mapRuns {α β : Type} (f : α → β) {m : SailM α} {s : State}
    {P : β → State → Prop} (h : Runs m s (fun a t => P (f a) t)) :
    Runs (f <$> m) s P := by
  obtain ⟨a, t, run, post⟩ := h
  exact ⟨f a, t, by simp only [Functor.map, EStateM.map, run], post⟩

private theorem featureFrame (f : Feature) : FrameOk (IsFeatureImplemented f) :=
  fun s => ⟨featureAt s.regs f, s, feature_run f s, Frame.refl s⟩

private theorem cast32 (x : BitVec 32) : (Sail.BitVec.castWidth x : BitVec 32) = x :=
  BitVec.eq_of_toNat_eq (castWidth_toNat _ rfl)

/-- The actual aligned, untagged, nontransactional four-byte read. Supply the translation run
and the physical read at the address it returns. The result retains the supplied
register file and physical memory. -/
theorem StepFetch.fetchMemory_of_translate (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false)
        (transaction : acc.transactional = false)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (translateRead : ∀ st, Frame s st →
      ∃ d u, AArch64_TranslateAddress va acc true 4 st = .ok d u ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get u.regs = false ∧
        ∀ v, Frame u v →
          Runs (PhysMemRead d 4 acc none) v (fun p t =>
            p = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧ t.regs = regs ∧ t.mem = mem)) :
    Runs (AArch64_MemSingle_read va 4 acc true) s
      (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem) := by
  unfold AArch64_MemSingle_read AArch64_MemSingle_read__1
  refine mapRuns _ ?_
  refine Runs.bind (Runs.assert (by decide) ?_)
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1631) fun l _ h => ?_))
  refine mapRuns _ (Runs.frameOk (FrameOk.undefBvAt l _) fun _ _ q => ?_)
  have f0 := h.trans q
  refine Runs.bind (Runs.frameOk (featureFrame .FEAT_LSE2) fun _ t h => ?_)
  have f1 := f0.trans h
  refine Runs.ite
    (fun _ => Runs.bind (Runs.bind ⟨true, t, within16_ok va aligned t, Runs.assert rfl ?_⟩))
    (fun _ => Runs.bind (Runs.assert (aligned4_ok va aligned) ?_))
  all_goals
    refine Runs.bind (Runs.bind (Runs.frameOk (featureFrame .FEAT_MTE2) fun _ _ frame => ?_))
    have f2 := f1.trans frame
    refine Runs.pure ?_
    simp only [tag, Bool.and_false, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.pure ?_)
    obtain ⟨d, u, run, noFault, idle, phys⟩ := translateRead _ f2
    refine Runs.bind ⟨d, u, run, ?_⟩
    have notFault : IsFault d = false := by rw [IsFault, noFault]; rfl
    simp only [notFault, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.frameOk (featureFrame .FEAT_TME) fun tme v ht => ?_)
    refine Runs.ite (fun _ => ?_) (fun _ => ?_)
    all_goals
      try simp only [transaction, Bool.false_eq_true, ite_false, pure_bind]
      try dsimp only
    all_goals
      refine Runs.bind (Runs.bind (Runs.frameOk (featureFrame .FEAT_MTE2) fun _ z hm => ?_))
      have f3 := ht.trans hm
      refine Runs.pure ?_
      simp only [tag, Bool.and_false, Bool.false_eq_true, ite_false]
      have off : Register.SPESampleInFlight.get z.regs = false := by rw [f3.1, idle]
      refine Runs.bind ⟨false, z, ?_, ?_⟩
      · change EStateM.Result.ok (Register.SPESampleInFlight.get z.regs) z = _
        rw [off]
      · simp only [Bool.false_eq_true, ite_false]
        refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1632) fun l _ h => ?_))
        refine Runs.frameOk (FrameOk.undefBool l) fun _ y j => ?_
        have f4 := f3.trans (h.trans j)
        -- The aligned, nonsplit access is atomic in every cache-attribute case.
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
                   pure_bind, ite_self]
        refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1633) fun l _ h => ?_))
        refine Runs.frameOk (FrameOk.ofQuiet (Quiet.physMemRetStatus l)) fun _ readState k => ?_
        refine Runs.bind
            (mapRuns _ (Runs.mono (phys readState (f4.trans (h.trans k))) fun p final hp => ?_))
        obtain ⟨rfl, hr, hm⟩ := hp
        dsimp only
        have status : IsFault__2 (CreatePhysMemRetStatus Fault.Fault_None) = false := rfl
        simp only [status, Bool.false_eq_true, ite_false, cast32]
        exact Runs.pure ⟨rfl, hr, hm⟩

theorem StepFetch.result_after_ok {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    {Q : α → State → Prop} {P : EStateM.Result (Sail.Error ArmFull.exception) State β → Prop}
    (completed : Runs m s Q) (next : ∀ a t, Q a t → P (k a t)) : P ((m >>= k) s) := by
  obtain ⟨a, t, sourceEq, q⟩ := completed
  rw [IsaWitness.Std.Regime.bind_okS sourceEq]
  exact next a t q

/-- A faulting instruction read reaches AArch64_Abort on the actual
descriptor and state returned by translation. -/
theorem StepFetch.fetchMemory_abort_of_translate (s : State) (va : BitVec 64)
    (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false)
        (Q : AddressDescriptor → State → Prop)
    (translateFault : ∀ st, Frame s st →
      ∃ ad u, AArch64_TranslateAddress va acc true 4 st = .ok ad u ∧ IsFault ad = true ∧ Q ad u) :
    ∃ (ad : AddressDescriptor) (u : State) (tail : Unit → SailM (BitVec 32)), Q ad u ∧
      AArch64_MemSingle_read va 4 acc true s = (AArch64_Abort va ad.fault >>= tail) u := by
  have raw : ∃ (ad : AddressDescriptor) (u : State) (tail : Unit → SailM (BitVec 32)), Q ad u ∧
      AArch64_MemSingle_read__1 va 4 acc true false s = (AArch64_Abort va ad.fault >>= tail) u := by
    let stopsAtAbort (result : EStateM.Result (Sail.Error ArmFull.exception) State (BitVec 32)) :=
      ∃ (ad : AddressDescriptor) (u : State) (tail : Unit → SailM (BitVec 32)), Q ad u ∧
        result = (AArch64_Abort va ad.fault >>= tail) u
    change stopsAtAbort (AArch64_MemSingle_read__1 va 4 acc true false s)
    unfold AArch64_MemSingle_read__1
    have sizeOk : ArmFull.assert ((4 == 1) || ((4 == 2) || ((4 == 4) || ((4 == 8) || (4 == 16)))))
        "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := rfl
    rw [IsaWitness.Std.Regime.bind_okS sizeOk]
    refine StepFetch.result_after_ok (P := stopsAtAbort)
      (Runs.frameOk (FrameOk.bind (FrameOk.occ 1631)
        (fun label => FrameOk.map (Sail.BitVec.castWidth (m := 32)) (FrameOk.undefBvAt label 32)))
        (fun _ _ f => f)) fun _ t frame => ?_
    refine StepFetch.result_after_ok (P := stopsAtAbort) (⟨_, t, show HaveLSE2Ext () t =
      .ok (featureAt t.regs .FEAT_LSE2) t by rw [HaveLSE2Ext, feature_run], rfl⟩ :
      Runs (HaveLSE2Ext ()) t (fun _ u => u = t)) fun lse u same => ?_
    subst u
    cases lse <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      first
      | refine StepFetch.result_after_ok (P := stopsAtAbort)
          (Runs.assert (aligned4_ok va aligned) rfl :
            Runs (ArmFull.assert (IsAligned__1 va 4)
                  "sail-inputs/03-v8_base.sail:27993.42-27993.43") t
              (fun _ u => u = t)) fun _ u hu => ?_
      | refine StepFetch.result_after_ok (P := stopsAtAbort)
          (Runs.bind ⟨true, t, within16_ok va aligned t, Runs.assert rfl rfl⟩ :
            Runs (do
              let b ← AllInAlignedQuantity va 4 16
              ArmFull.assert b "sail-inputs/03-v8_base.sail:27991.54-27991.55") t
              (fun _ u => u = t)) fun _ u hu => ?_
    all_goals
      subst u
      have tagQuery : (do
          let enabled ← HaveMTE2Ext ()
          pure (enabled && acc.tagchecked) : SailM Bool) t = .ok false t := by
        rw [IsaWitness.Std.Regime.bind_okS (show HaveMTE2Ext () t = .ok (featureAt t.regs
            .FEAT_MTE2) t by
          rw [HaveMTE2Ext, feature_run])]
        simp [tag, pure, EStateM.pure]
      refine StepFetch.result_after_ok (P := stopsAtAbort)
        (⟨false, t, tagQuery, rfl, rfl⟩ :
          Runs (do let enabled ← HaveMTE2Ext (); pure (enabled && acc.tagchecked)) t
            (fun value u => value = false ∧ u = t)) fun value u h => ?_
      obtain ⟨valueEq, stateEq⟩ := h
      subst value
      subst u
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      obtain ⟨ad, u, sourceEq, faulty, h⟩ := translateFault t frame
      refine StepFetch.result_after_ok (P := stopsAtAbort)
        (⟨ad, u, sourceEq, faulty, h⟩ :
          Runs (AArch64_TranslateAddress va acc true 4) t
            (fun result state => IsFault result = true ∧ Q result state)) ?_
      intro result state post
      simp only [post.1, ite_true]
      exact ⟨result, state, _, post.2, rfl⟩
  obtain ⟨ad, u, tail, h, sourceEq⟩ := raw
  refine ⟨ad, u, tail, h, ?_⟩
  unfold AArch64_MemSingle_read
  simp only [Functor.map, EStateM.map, sourceEq, cast32]
  cases (AArch64_Abort va ad.fault >>= tail) u <;> rfl


end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

/-- A translated instruction fetch uses the selected PA and leaf update and sets the guarded bit
shown by the view. The read from that PA keeps the resulting registers and memory. -/
theorem StepFetch.fetchTranslate_of_equiv (equiv : TranslateEquiv) (s : State) (va : BitVec 64)
    (acc : AccessDescriptor) (c : Cfg) (scope : InScope s va acc c)
        (fetch : accessOf acc true = fetchAccess)
    (aligned : va.toNat % 4 = 0) (word : BitVec 32) (view : fetchWord? s va = some word) :
    ∃ (pa : Nat) (u : Option LeafUpdate) (d : AddressDescriptor) (t : State),
      okResult (translate c (memOf s) fetchAccess va) = some (pa, u) ∧
      AArch64_TranslateAddress va acc true 4 s = .ok d t ∧
      d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get t.regs = false ∧
      t.regs = Register.InGuardedPage.set (fetchGuarded s va) s.regs ∧
      t.mem = applyUpdate c.ee s.mem u ∧
      ∀ v, Frame t v →
        Runs (PhysMemRead d 4 acc none) v
          (fun result final => result = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧
            final.regs = t.regs ∧ final.mem = t.mem) := by
  obtain ⟨pa, u, b0, b1, b2, b3, ok, regular, byte0, byte1, byte2, byte3, assembled⟩ :=
    fetchWord_physBytes s va c scope.cfg aligned word view
  let r := translate c (memOf s) fetchAccess va
  obtain ⟨attrs, nG, gp, one⟩ := okResult_singleton r pa u ok
  have agrees := equiv s va acc true 4 c scope
  dsimp only at agrees
  rw [fetch] at agrees
  cases run : AArch64_TranslateAddress va acc true 4 s with
  | error e t => simp only [run] at agrees
  | ok d t =>
    simp only [run] at agrees
    obtain ⟨a, member, agreement, regs, mem, _⟩ := agrees
    change a ∈ r.alts at member
    rw [one, List.mem_singleton] at member
    subst a
    obtain ⟨-, noFault, physical, -, -⟩ := agreement
    have gpView : fetchGuarded s va = gp := by
      unfold fetchGuarded el0FetchGuarded?
      simp only [scope.cfg]
      change (okGuarded r).getD false = gp
      simp only [okGuarded, one, Option.getD_some]
    obtain ⟨level, addr, leaf, tab, reached, bit⟩ :=
      translate_ok_gp c (memOf s) fetchAccess va _ (by rw [one]; exact List.mem_singleton_self _) _
          _ _ _ rfl
    have hRegs : t.regs = Register.InGuardedPage.set (fetchGuarded s va) s.regs := by
      unfold RegsAfter at regs
      rw [fetch] at regs
      change (match r.leaf with
        | some (_, _, d, _) => t.regs = Register.InGuardedPage.set (d.getLsbD 50) s.regs
        | none => t.regs = s.regs) at regs
      rw [reached] at regs
      simpa only [bit, gpView] using regs
    have idle : Register.SPESampleInFlight.get t.regs = false := by
      rw [hRegs]
      change s.regs.bank_Bool Bank_Bool.SPESampleInFlight = false
      exact scope.noSPE
    refine ⟨pa, u, d, t, ok, rfl, noFault, idle, hRegs, mem, ?_⟩
    intro v frame
    have bytes : v.mem = applyUpdate c.ee s.mem u := frame.2.1.trans mem
    have excludedG : d.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat := by
      intro h
      simp [isMMIO, ← physical, h] at regular
    have excludedU : d.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat := by
      intro h
      simp [isMMIO, ← physical, h] at regular
    have h0 : v.mem.get? d.paddress.address.toNat = some b0 := by rwa [bytes, physical]
    have h1 : v.mem.get? (d.paddress.address.toNat + 1) = some b1 := by rwa [bytes, physical]
    have h2 : v.mem.get? (d.paddress.address.toNat + 2) = some b2 := by rwa [bytes, physical]
    have h3 : v.mem.get? (d.paddress.address.toNat + 3) = some b3 := by rwa [bytes, physical]
    have hr := physMemRead4_ok d acc none excludedG excludedU h0 h1 h2 h3
    exact ⟨_, _, hr, Prod.ext rfl assembled.symm, frame.1, frame.2.1⟩

end IsaWitness.Std.UserView
