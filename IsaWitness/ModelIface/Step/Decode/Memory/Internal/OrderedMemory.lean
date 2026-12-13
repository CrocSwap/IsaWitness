/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedChunk
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryAlignmentFault
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Regime IsaWitness.Std.Mem.Store
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- Actual scalar acquire/release alignment from the EL0 SCTLR and LSE2 quantity check. -/
def orderedAlignmentFault (s : State) (va : BitVec 64) (n : Nat) : Bool :=
  !IsAligned__1 va n && (_get_SCTLRType_nAA (LdstKit.sctlr0 s.regs) == 0#1) && !inQuantity16Flag va
      n

theorem orderedAlignment_run {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (c : Cfg) (scope : InScope s va acc c) (current : Frame s t) (memory : MemPremises s)
    (gpr : acc.acctype = .AccessType_GPR) (exclusive : acc.exclusive = false)
        (atomic : acc.atomicop = false)
    (noRcw : acc.rcw = false) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
        (bound : n ≤ 16) :
    Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = orderedAlignmentFault s va n ∧ Frame t u) := by
  cases aligned : IsAligned__1 va n
  · have prem : MemPremises t :=
      ⟨current.1 ▸ memory.lse2, current.1 ▸ memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) current.1).trans memory.noAlignCheck⟩
    have guard := unalignedLse2_run (s := t) (va := va) (current.1.symm ▸ scope.execEL0)
      (current.1.symm ▸ scope.noA32) (current.1.symm ▸ scope.aa64el0) prem gpr noRcw
          scope.plain.2.2.2.1 bound
    simp only [aligned, Bool.not_false, ite_true, orderedAlignmentFault, Bool.true_and]
    refine guard.mono fun b u ⟨result, frame⟩ => ⟨?_, frame⟩
    simp only [exclusive, atomic, Bool.false_or, Bool.false_eq_true, ite_false, ordered,
               Bool.true_and, current.1] at result
    cases naa : _get_SCTLRType_nAA (LdstKit.sctlr0 s.regs) == 0#1 <;> simpa only
        [naa, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ite_false, ite_true] using result
  · simp only [orderedAlignmentFault, aligned, Bool.not_true, Bool.false_and, Bool.false_eq_true,
               ite_false]
    exact Runs.pure ⟨rfl, Frame.refl t⟩

theorem orderedMemPremises {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (memory : MemPremises s) (regs : t.regs = s.regs) : MemPremises t
        :=
  ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
    (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩

theorem quantityGate_true {s t : State} {va : BitVec 64} {n : Nat}
    (regs : t.regs = s.regs) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n) :
    (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) t = .ok
        true t :=
      by
  have lse : HaveLSE2Ext () t = .ok true t := by rw [HaveLSE2Ext, feature_run, regs, memory.lse2]
  have h16 : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS lse]
  simp only [ite_true]
  unfold AllInAlignedQuantity
  rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ t = .ok () t by rw [h16]; rfl)]
  exact congrArg (fun b => EStateM.Result.ok b t) quantity

theorem orderedBigEndian_run {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (little : runVal (BigEndian acc.acctype) s = some false) (regs : t.regs = s.regs) :
    BigEndian acc.acctype t = .ok false (LdstKit.bigEndState t) := by
  rw [gpr] at little ⊢
  have initial := LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0
  unfold runVal at little
  rw [initial] at little
  have atCut := LdstKit.bigEndian_run t (regs.symm ▸ scope.execEL0) (regs.symm ▸ scope.aarch64)
    (regs.symm ▸ scope.noA32) (regs.symm ▸ scope.aa64el0)
  have eq : LdstKit.bigEnd t.regs = false := by rw [regs]; exact Option.some.inj little
  rwa [eq] at atCut

theorem atomicRead_quantity {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va
                                    n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    NormalOrTaken (Mem_read__2 va n acc false false) s (fun _ t => t.regs = s.regs) := by
  let aligned := IsAligned__1 va n
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641) (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
      (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _ u
      second => ?_
  have initial := frame.trans second
  refine normalOrTaken_bind (normalOrTaken_of_run (guard u initial)) fun _ before result => ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have ready := initial.trans checked
  rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨true, before,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ before
    (fun v t => v = true ∧ t = before)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf before = memOf s := by unfold memOf; rw [ready.2.1]
  have chunk := atomicReadChunk_normal_or_fault currentScope (.inl gpr)
      (orderedMemPremises scope memory ready.1)
    aligned quantity width ordered
    (by rw [sameMem]; intro alt member pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt member pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
    (fun t same => entry t (same.trans ready.1))
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault⟩
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
    have eq := same.trans ready.1
    have endian := orderedBigEndian_run scope gpr little eq
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.bigEndState done, ?_, (frame_bigEndState done).1.trans eq⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault]⟩

theorem atomicStore_quantity {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
        (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va
                                    n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    NormalOrTaken (Mem_set__2 va n acc false false value) s (fun _ t => t.regs = s.regs) := by
  let aligned := IsAligned__1 va n
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1646) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1647) FrameOk.undefBool) (fun _ _ f => f))) fun _ u second => ?_
  have initial := frame.trans second
  refine normalOrTaken_bind (normalOrTaken_of_run (guard u initial)) fun _ before result => ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have prep := initial.trans checked
  have endian := orderedBigEndian_run scope gpr little prep.1
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨false, _, endian, rfl, rfl⟩ :
    Runs (BigEndian acc.acctype) before (fun v t => v = false ∧ t = LdstKit.bigEndState before)))
    fun _ t effect => ?_
  obtain ⟨rfl, fixed⟩ := effect
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let after := LdstKit.bigEndState before
  have ready := prep.trans (frame_bigEndState before)
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨true, after,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ after
    (fun v t => v = true ∧ t = after)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.assert (s := after) (P := fun _ t => t = after) sizeOK rfl)) fun _ t same => ?_
  subst t
  simp only [Sail.BitVec.castWidth_eq]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf after = memOf s := by unfold memOf; rw [ready.2.1]
  rcases atomicStoreChunk_normal_or_fault currentScope gpr (orderedMemPremises scope memory ready.1)
    aligned value quantity width ordered (by rw [sameMem]; exact backing)
    (fun t same => entry t (same.trans ready.1)) with ⟨out, done, result, post⟩ | fault
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
    exact Or.inl ⟨out, done, result, same.trans ready.1⟩
  · exact Or.inr fault


theorem orderedRoomAtLane {s t : State} {va : BitVec 64} {n i : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (lanes : ∀ j < n, InScope s (va + BitVec.ofNat 64 j) acc c)
    (memory : MemPremises s) (stable : CrossingReadMemory s c acc va n t.mem)
    (regs : t.regs = s.regs) (inside : i < n) :
    InScope t (va + BitVec.ofNat 64 i) acc c ∧ MemPremises t :=
  ⟨inScope_transport (lanes i inside) regs (stable.1 i inside) stable.2,
   orderedMemPremises scope memory regs⟩

private theorem orderedRead_cross {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
        (memory : MemPremises s)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
     (fun b u => b = false ∧ Frame t u))
    (lanes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (backed : ∀ i < n, ∀ aligned t, t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ j < 1, isMMIO (pa + j) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    NormalOrTaken (Mem_read__2 va n acc false false) s (fun _ t => t.regs = s.regs) := by
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned (.inr width) check))
  have misaligned := isAligned1_false va n (.inr width) aligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  have raw := memRead2_byteCross_of_guard scope data memory guard width false misaligned crosses
      noHalves
    (fun _ _ mem => CrossingReadMemory s c acc va n mem) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i inside flag t regs stable
    obtain ⟨here, prem⟩ := orderedRoomAtLane scope lanes memory stable regs inside
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    have outcome := orderedReadChunk_normal_or_fault here data prem flag quantity (.inl rfl) ordered
      (backed i inside flag t regs stable) (fun u eq => entry u (eq.trans regs))
    unfold AArch64_MemSingle_read
    rcases outcome with ⟨value, u, completed, post⟩ | ⟨u, fault⟩
    · obtain ⟨same, readAddresses, present⟩ := readDataPost_scopeFrame data.data post
      refine .inl ⟨value, u, by simp only [Functor.map, EStateM.map, completed,
                                           Sail.BitVec.castWidth_eq],
        same.trans regs, ?_, fun address wasPresent => present address
          (stable.2 address wasPresent)⟩
      intro j limit
      exact (readAddresses _ _).trans (stable.1 j limit)
    · exact .inr ⟨u, by simp only [Functor.map, EStateM.map, fault]⟩
  rcases raw with ⟨v, t, completed, regs, _⟩ | fault
  · exact .inl ⟨v, t, completed, regs⟩
  · exact .inr fault

private theorem orderedStore_cross {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
        (crosses : ¬ inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
     (fun b u => b = false ∧ Frame t u))
    (lanes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (ram : ∀ i < n, ∀ aligned t, t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    NormalOrTaken (Mem_set__2 va n acc false false value) s (fun _ t => t.regs = s.regs) := by
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned (.inr width) check))
  have misaligned := isAligned1_false va n (.inr width) aligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by rw [gpr]
  have raw := memSet2_byteCross_of_guard scope endian memory guard noHalves value width false
      misaligned crosses little
    (CrossingReadMemory s c acc va n) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i inside flag byte t regs stable
    obtain ⟨here, prem⟩ := orderedRoomAtLane scope lanes memory stable regs inside
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    have outcome := orderedStoreChunk_normal_or_fault here gpr prem flag byte quantity (.inl rfl)
        ordered
      (by intro alt member pa a g p result
          obtain ⟨ordinary, bound, _⟩ := ram i inside flag t regs stable alt member pa a g p result
          refine ⟨fun j hj => ?_, bound⟩
          simpa only [show j = 0 by omega, Nat.add_zero] using ordinary)
      (fun u same => entry u (same.trans regs))
    unfold AArch64_MemSingle_set
    rcases outcome with ⟨_, u, completed, post⟩ | ⟨u, fault⟩
    · have future j (hj : j < n) := storeDataPost_scopeFrame (.inl gpr) flag
        (Sail.BitVec.castWidth byte) post (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa a g p result desc found k within b offset
          simpa only [show k = 0 by omega, Nat.add_zero] using
            (ram i inside flag t regs stable alt member pa a g p result).2.2 j hj desc
              (by rw [← stable.1 j hj]; exact found) b offset)
      have effect := future i inside
      exact .inl ⟨_, u, completed, effect.1.trans regs,
        fun j hj => (future j hj).2.1.trans (stable.1 j hj),
        fun address present => effect.2.2 address (stable.2 address present)⟩
    · exact .inr ⟨u, fault⟩
  rcases raw with ⟨v, t, completed, regs, _⟩ | fault
  · exact .inl ⟨v, t, completed, regs⟩
  · exact .inr fault


theorem orderedCross_width {va : BitVec 64} {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n) :
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ IsAligned__1 va n = false := by
  have notByte : n ≠ 1 := by
    rintro rfl
    exact crosses (inQuantity16_of (by omega) (by omega))
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned width check))
  exact ⟨width.resolve_left notByte, isAligned1_false va n width aligned⟩

open IsaWitness.Std.UserView.Decode in
/-- A scalar acquire read takes its exact early alignment abort, or transfers
through the actual single chunk or byte-crossing path. -/
public theorem orderedMemRead_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (ready : PlainGprReadReady s va n acc c) (gpr : acc.acctype = .AccessType_GPR)
    (data : DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (∃ value t, Mem_read va n acc s = .ok value t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨scope, lanes, memory, little, whole, bytes, entry⟩ := ready
  have gate t (frame : Frame s t) := orderedAlignment_run (n := n) c scope frame memory gpr
    data.plain.1 data.plain.2.1 data.plain.2.2 ordered
        (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  cases fault : orderedAlignmentFault s va n
  · have good t (frame : Frame s t) := by simpa only [fault] using gate t frame
    have raw : NormalOrTaken (Mem_read__2 va n acc false false) s (fun _ t => t.regs = s.regs) := by
      by_cases qty : inQuantity16 va n
      · exact atomicRead_quantity scope gpr memory width qty
          (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) little good (whole qty) entry
      · obtain ⟨nonByte, misaligned⟩ := orderedCross_width width qty
        refine orderedRead_cross scope gpr data memory nonByte qty ordered ?_ (lanes qty) ?_ entry
        · intro t frame
          simpa only [misaligned, Bool.not_false, ite_true] using good t frame
        · intro i inside aligned t regs stable alt member pa a g p result
          obtain ⟨ordinary, bound, present⟩ :=
            bytes qty i inside aligned t regs stable alt member pa a g p result
          refine ⟨fun j hj => ?_, bound, present⟩
          simpa only [show j = 0 by omega, Nat.add_zero] using ordinary
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold Mem_read
    rcases raw with ⟨v, t, read, regs⟩ | ⟨t, failed⟩
    · exact .inl ⟨v, t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq], regs⟩
    · exact .inr ⟨t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, failed]⟩
  · apply Or.inr
    exact memRead_alignmentFault_taken width
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
      scope.plain.2.2.2.1 entry

/-- A scalar release store takes its exact early alignment abort, or transfers
through the actual single chunk or byte-crossing path. -/
public theorem orderedMemStore_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (lanes : ¬ inQuantity16 va n → ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (whole : inQuantity16 va n → ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n))
                                          va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (bytes : ¬ inQuantity16 va n → ∀ i < n, ∀ aligned t, t.regs = s.regs →
      CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ t, Mem_set va n acc value s = .ok () t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_set va n acc value s = .error (.User (.Error_ExceptionTaken ())) t := by
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  have gate t (frame : Frame s t) :=
    orderedAlignment_run (n := n) c scope frame memory gpr exclusive atomic noRcw ordered
    (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  cases fault : orderedAlignmentFault s va n
  · have good t (frame : Frame s t) := by simpa only [fault] using gate t frame
    have raw : NormalOrTaken (Mem_set__2 va n acc false false value) s
        (fun _ t => t.regs = s.regs) :=
      by
      by_cases qty : inQuantity16 va n
      · exact atomicStore_quantity scope gpr memory value width qty
          (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) little good (whole qty) entry
      · obtain ⟨nonByte, misaligned⟩ := orderedCross_width width qty
        refine orderedStore_cross scope gpr memory value nonByte qty ordered little ?_ (lanes qty)
            (bytes qty) entry
        intro t frame
        simpa only [misaligned, Bool.not_false, ite_true] using good t frame
    rcases raw with ⟨out, t, written, regs⟩ | failed
    · cases out
      exact .inl ⟨t, written, regs⟩
    · exact .inr failed
  · exact .inr (memSet2_alignmentFault_taken false false value
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false,
                                     fault] using gate t frame) scope.plain.2.2.2.1 entry)

end IsaWitness.Std.Translate.Proof
