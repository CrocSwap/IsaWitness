/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair
import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle
import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Logged single-copy data reads

Additive event-tracking companions of `readSingleChunk_run`, `memRead2_quantity_run` and
`readQuantity_plan`, for an aligned, non-pair data load. They add what those lemmas leave out:
the successful read appends the translation walk's events and then exactly one physical read
event. That event carries the translated physical address, the width, the virtual address and
the access kind of the descriptor. For a `GPR` load that kind is explicit
(`gprAccessKind_explicit`); an `ASIMD` load logs an architecture-specific kind. -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem runs_both {α : Type} {m : SailM α} {s : State} {P Q : α → State → Prop}
    (h1 : Runs m s P) (h2 : Runs m s Q) : Runs m s (fun v t => P v t ∧ Q v t) := by
  obtain ⟨v, t, e1, p⟩ := h1
  obtain ⟨v', t', e2, q⟩ := h2
  rw [e1] at e2
  cases e2
  exact ⟨v, t, e1, p, q⟩

/-- A general-register access logs an explicit access kind. (An `ASIMD` access logs
`AK_arch (SAcc_ASIMD _)` instead.) -/
theorem gprAccessKind_explicit {acc : AccessDescriptor} (h : acc.acctype = .AccessType_GPR) :
    ∃ k, AccessDescriptor_to_Access_kind acc = .AK_explicit k := by
  simp [AccessDescriptor_to_Access_kind, h]

/-- `PhysMemRead` of ordinary, present memory appends exactly its read event. -/
theorem physMemRead_logged {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor} {t : State}
    (regular : isMMIO ad.paddress.address.toNat = false)
    (present : ∀ i < n, ∃ b, t.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (PhysMemRead ad n acc none) t (fun r t' => IsFault__2 r.1 = false ∧
      t'.events = t.events.push (.memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
        (AccessDescriptor_to_Access_kind acc) false)) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp regular
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG' : ((n ≥b 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
      ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG, Bool.and_false]
  unfold PhysMemRead
  dsimp only
  refine Runs.ite (fun hc => absurd (hG'.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  refine Runs.ite (fun hc => absurd (hU.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  obtain ⟨v, hv, -⟩ := readBytes_run n ad.paddress.address.toNat
    { t with events := t.events.push (.memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false) } present
  have hrun : (PreSail.sail_mem_read (read_request acc none n ad.vaddress ad.paddress.address) :
      SailM (Sail.Result ((BitVec (8 * n)) × Option Bool) Fault)) t =
      .ok (Sail.Result.Ok (v, none))
          { t with events := t.events.push (.memRead ad.paddress.address.toNat n
        (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } := by
    unfold PreSail.sail_mem_read
    simp only [bind, EStateM.bind, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, read_request, Option.map_some]
    rw [hv]
    rfl
  exact Runs.bind ⟨_, _, hrun, Runs.pure ⟨rfl, rfl⟩⟩

private theorem physicalReadWord_logged {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {t : State} (regular : isMMIO ad.paddress.address.toNat = false)
    (present : ∀ i < n, ∃ b, t.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (physicalReadWord ad n acc) t (fun _ t' =>
      t'.events = t.events.push (.memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
        (AccessDescriptor_to_Access_kind acc) false)) := by
  unfold physicalReadWord
  refine Runs.bind ((physMemRead_logged (acc := acc) regular present).mono fun r u ⟨ok, ev⟩ => ?_)
  simp only [ok, Bool.false_eq_true, ↓reduceIte]
  exact Runs.pure ev

private theorem transferAtomic_aligned (address : BitVec 64) (ad : AddressDescriptor)
    (acc : AccessDescriptor) (initial : Bool) (s : State)
    (excl : acc.exclusive = false) (atom : acc.atomicop = false) :
    Runs (transferAtomic address ad acc true false initial) s (fun b t => b = true ∧ t = s) := by
  unfold transferAtomic
  refine Runs.ite (fun _ => Runs.pure ⟨rfl, rfl⟩) (fun _ => ?_)
  simp only [excl, atom, Bool.false_or]
  refine Runs.ite (fun _ => ?_) (fun _ => ?_)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact Runs.pure ⟨rfl, rfl⟩
  · simp only [↓reduceIte, Bool.not_false]
    exact Runs.pure ⟨rfl, rfl⟩

/-- An aligned, non-pair `AArch64_MemSingle_read__1` appends the walk's events and then one
read event at the translated physical address and the virtual address `va`. -/
theorem readSingleChunk_logged {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)) :
    Runs (AArch64_MemSingle_read__1 va n acc true false) s (fun _ t =>
      ∃ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts, ∃ pa a g p walk,
        alt.outcome = .ok pa a g p ∧
        t.events.toList = s.events.toList ++ walk ++
          [.memRead pa n (some va.toNat) (AccessDescriptor_to_Access_kind acc) false]) := by
  unfold AArch64_MemSingle_read__1
  refine Runs.bind (Runs.assert (by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f1 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun initial v f2 => ?_))
  have entry := f1.trans f2
  have J := inScope_same_regs_mem I entry.1 entry.2.1
  have hmem : memOf v = memOf s := by unfold memOf; rw [entry.2.1]
  have lse : featureAt v.regs .FEAT_LSE2 = true := entry.1 ▸ M.lse2
  have mte : featureAt v.regs .FEAT_MTE2 = false := entry.1 ▸ M.noMTE2
  refine Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, lse]) ?_)
  have le : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert le (Runs.pure (Runs.assert quantity ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mte]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ((translateAddress J (A.data.elim Or.inl (fun h => Or.inr (Or.inr h))) true
      _).mono
    fun ad translated proof => ?_)
  obtain ⟨alt, member, events, agrees, walk, _⟩ := proof
  simp only [hmem] at member
  obtain ⟨pa, attrs, ng, gp, success, regular, -, present⟩ := allGood alt member
  rw [success] at agrees
  obtain ⟨actualVA, status, actualPA, _, _⟩ := agrees
  have noFault : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  have dataBase : leafBase acc (translate c (memOf v) (accessOf acc true) va) v = v := by
    unfold leafBase
    split
    · exact regsAt_data (by rcases A.data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [dataBase] at walk
  have walkS : FrameUpd c.ee s translated events alt.update := by
    simpa only [List.nil_append] using entry.ev.then_upd walk
  have noTags : featureAt translated.regs .FEAT_MTE2 = false := walkS.1 ▸ M.noMTE2
  have quiet : Register.SPESampleInFlight.get translated.regs = false := walkS.1 ▸ I.noSPE
  simp only [noFault, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [I.plain.1, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, noTags]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (v := false)
    (show readReg Register.SPESampleInFlight translated = .ok false translated from
      congrArg (fun b => EStateM.Result.ok b translated) quiet) ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f3 =>
    Runs.frameOk (FrameOk.undefBool label) fun seed stage f4 => ?_))
  refine Runs.bind ((transferAtomic_aligned va ad acc seed stage A.plain.1 A.plain.2.1).mono
    fun atomic m hm => ?_)
  obtain ⟨rfl, rfl⟩ := hm
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f5 =>
    Runs.frameOk (FrameOk.undefPMRS label) fun initStatus ready f6 => ?_))
  have readyFrame := ((f3.trans f4).trans f5).trans f6
  have whole := walkS.then_frame readyFrame
  have actualRegular : isMMIO ad.paddress.address.toNat = false := by
    rw [actualPA]
    simpa only [Nat.add_zero] using regular 0 (by omega)
  have actualPresent : ∀ i < n, ∃ b, ready.mem.get? (ad.paddress.address.toNat + i) = some b := by
    rw [whole.2.1, actualPA]
    intro i hi
    exact Option.isSome_iff_exists.mp (present i hi)
  change Runs (readSinglePhysical ad n acc true false true initStatus initial) ready _
  rw [transferRead_eq _ _ _ _ _ _ _ _ (by omega) (fun h => absurd h Bool.false_ne_true)]
  unfold transferRead
  simp only [↓reduceIte]
  refine (physicalReadWord_logged actualRegular actualPresent).mono fun _ final ev => ?_
  refine ⟨alt, member, pa, attrs, ng, gp, events, success, ?_⟩
  rw [ev, Array.toList_push, whole.2.2.1, actualVA, actualPA]

/-- `Mem_read__2` of an aligned, non-pair single-quantity data load: `memRead2_quantity_run`'s
conclusion, plus the walk's events followed by one read event at `va`. -/
theorem memRead2_quantity_logged {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} {hi : Bool} (I : InScope s va acc c) (A : DataLoadAcc acc)
    (M : MemPremises s) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (ha : isAligned va n = true)
    (hv : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) :
    Runs (Mem_read__2 va n acc false hi) s (fun v u =>
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n v u ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts, ∃ pa a g p walk,
        alt.outcome = .ok pa a g p ∧
        u.events.toList = s.events.toList ++ walk ++
          [.memRead pa n (some va.toNat) (AccessDescriptor_to_Access_kind acc) false]) := by
  have hp : false = true → n = 8 ∨ n = 16 := fun h => absurd h Bool.false_ne_true
  have ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → true = true := fun _ => rfl
  have hA : IsAligned__1 va (n : Int) = true := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      readAlignment (aligned := true) hn hp (by
          simpa only [Bool.false_eq_true, ↓reduceIte] using ha)
  have hnv : (acc.acctype == .AccessType_NV2) = false := by
    rcases A.data with h | h <;> rw [h] <;> rfl
  have p : LdstKit.BigEnd.bigEndPre s.regs := ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
  have hbe : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at hle
    rw [LdstKit.BigEnd.bigEndian_run' _ hnv s p] at hle
    exact Option.some.inj hle
  unfold Mem_read__2
  dsimp only
  simp only [hA, hv, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f1 =>
    Runs.frameOk (FrameOk.undefConstraint label) fun _ _ f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f3 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun _ _ f4 => ?_))
  have preFrame := ((f1.trans f2).trans f3).trans f4
  refine Runs.bind ((readAlignGate I A M preFrame.1 ordered).mono fun _ t gate => ?_)
  obtain ⟨rfl, gateFrame⟩ := gate
  simp only [Bool.false_eq_true, ↓reduceIte]
  have frame := preFrame.trans gateFrame
  have It := inScope_same_regs_mem I frame.1 frame.2.1
  have hm : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
  have lse : featureAt t.regs .FEAT_LSE2 = true := frame.1 ▸ M.lse2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, lse]) ?_)))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
  rw [show (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = true
      from hq]
  simp only [↓reduceIte]
  have good : ∀ alt ∈ (translate c (memOf t) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome := by
    rw [hm, frame.2.1]
    exact hall
  have Mt : MemPremises t :=
    ⟨frame.1 ▸ M.lse2, frame.1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) frame.1).trans M.noAlignCheck⟩
  refine runs_map ((runs_both (readSingleChunk_run true false It A Mt hn hp hq good ordered)
    (readSingleChunk_logged It A Mt hn hq good)).mono fun value u ⟨post, logged⟩ => ?_)
  rw [hm] at post logged
  have post := ReadPost.before frame post
  obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := id post
  have be : LdstKit.BigEnd.bigEnd0 u.regs = false := by rw [hr]; exact hbe
  refine Runs.bind ⟨_, _, LdstKit.BigEnd.bigEndian_run' _ hnv u (hr ▸ p), ?_⟩
  simp only [be, Bool.false_eq_true, ↓reduceIte]
  refine Runs.pure ⟨ReadPost.cast (ReadPost.cast (ReadPost.after post (frame_bigEndState u))), ?_⟩
  obtain ⟨alt, member, pa, a, g, q, walk, success, events⟩ := logged
  refine ⟨alt, member, pa, a, g, q, walk, success, ?_⟩
  rw [show (LdstKit.BigEnd.bigEndState u).events = u.events from (frame_bigEndState u).2.2.1,
    events, frame.2.2.1]

/-- `readQuantity_plan` for an aligned, non-pair load, plus its log: after the walk's events the
load appends one read event at the plan's first physical byte, with width `n` and virtual
address `va`. -/
theorem readQuantity_plan_logged {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} {hi : Bool} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (ha : isAligned va n = true)
    (hv : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hplan : readPlan s va n = some plan) (hok : PlanOk s va acc n plan)
    (hpres : ∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (hle : runVal (BigEndian acc.acctype) s = some false) :
    ∃ v u, Mem_read__2 va n acc false hi s = .ok v u ∧
      u.regs = s.regs ∧ (∀ i < n, v.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i) ∧
      u.mem = planUpd c.ee plan s.mem n ∧
      u.choiceState = s.choiceState ∧ u.cycleCount = s.cycleCount ∧ u.sailOutput = s.sailOutput ∧
      ∃ walk, u.events.toList = s.events.toList ++ walk ++
        [.memRead (plan.getD 0 (0, none)).1 n (some va.toNat) (AccessDescriptor_to_Access_kind acc)
            false] := by
  have hn0 : 0 < n := by omega
  have bound := inQuantity16_toNat hq (by omega) (by omega)
  let base := plan.getD 0 (0, none)
  let access : Access := { fetch := false, read := true, write := false, aligned := isAligned va n }
  have first : okResult (translate c (memOf s) access va) = some base := by
    have e := readPlan_entry hplan (i := 0) hn0
    rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at e
    simpa only [readAt?, I.cfg, Option.bind_eq_bind, Option.bind_some, access, base] using e
  have align_eq : translate c (memOf s) (accessOf acc true) va = translate c (memOf s) access va :=
      by
    rw [dataLoad_access A]
    simp only [access, ha]
  have entries : ∀ i < n, plan.getD i (0, none) = (base.1 + i, base.2) := by
    intro i hi
    obtain ⟨config, ok⟩ := translateLaneQ s va c access I.cfg base.1 base.2
      first i (by omega)
    have e := readPlan_entry hplan hi
    unfold readAt? at e
    simp only [config, Option.bind_eq_bind, Option.bind_some] at e
    change okResult (translate c (memOf s) access (va + BitVec.ofNat 64 i)) = _ at e
    exact Option.some.inj (e.symm.trans ok)
  have hlen := readPlan_length hplan
  have hupd : ∀ k, 0 < k → k ≤ n → planUpd c.ee plan s.mem k = applyUpdate c.ee s.mem base.2 := by
    intro k hk hkn
    simpa only [Nat.zero_add, planUpd, List.take_zero, List.foldl_nil] using
      planUpd_uniformChunk c.ee s.mem plan 0 k base.2 hk (by omega)
        (fun i hi => by
          have entry := congrArg Prod.snd (entries i (by omega))
          simpa only [Nat.zero_add] using entry)
  have hmemP : ∀ i < n, (base.1 + i, base.2) ∈ plan := by
    intro i hi
    rw [← entries i hi]
    exact readPlan_entry_mem (by omega)
  obtain ⟨attrs, ng, gp, alternatives⟩ := UserView.okResult_singleton _ base.1 base.2
    first
  have good : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome := by
    intro alt member
    rw [align_eq, alternatives, List.mem_singleton] at member
    subst alt
    have regular (i : Nat) (hi : i < n) : isMMIO (base.1 + i) = false :=
      hok.1 (base.1 + i, base.2) (hmemP i hi)
    refine ⟨base.1, attrs, ng, gp, rfl, regular, ?_, ?_⟩
    · have hw := hok.2.1 _ (hmemP (n - 1) (by omega))
      change base.1 + (n - 1) + 1 ≤ 2 ^ 56 at hw
      omega
    · intro i hi
      have present := hpres i hi
      rwa [hupd _ (by omega) (by omega), entries i hi] at present
  obtain ⟨v, u, ran, regs, bytes, memory, hc, hy, ho⟩ :=
    readQuantity_plan (pair := false) (aligned := true) (hi := hi) I A M hn (by intro h; cases h) hq
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using ha) (by intro h; cases h) hv hplan hok
          hpres hle
      (fun _ => rfl)
  obtain ⟨v', u', ran', -, alt, member, pa, a, g, p, walk, success, events⟩ :=
    memRead2_quantity_logged (hi := hi) I A M hn hq ha hv hle good
  rw [ran] at ran'
  cases ran'
  refine ⟨v, u, ran, regs, bytes, memory, hc, hy, ho, walk, ?_⟩
  rw [align_eq, alternatives, List.mem_singleton] at member
  subst alt
  cases success
  exact events


end IsaWitness.Std.Mem.Store
