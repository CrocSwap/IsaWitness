/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepSimdStructMult
public import IsaWitness.ModelIface.Decode.Export.FormsStepSimdStructSingle
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-! # Release.FormsStep.SimdStructureKit: structural Prog-equality for 40 SimdStructure forms -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.SimdStructureKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep

public theorem bti_eod_step {f : Form} {F1 F2 : Type} {enc1 : F1 → BitVec 32}
    {enc2 : F2 → BitVec 32} {P1 : F1 → Prog}
    {exec2 : IsaWitness.Forms.Impl.BtiStep.ExecSpec F2}
    {ks : List Nat} (to1 : F2 → F1)
    (henc : ∀ x, enc2 x = enc1 (to1 x))
    (hP : ∀ x, exec2.prog x = P1 (to1 x))
    (hdec : LoadStoreOrderedKit.EodDecodeEq f enc1
      (fun b x => LoadStoreOrderedKit.btiProg b (P1 x)) ks) :
    ∀ (c : Case F2), c ∈ IsaWitness.Forms.Impl.BtiStep.cases exec2 f.seeIndex ks →
      ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
        (x : F2) (pc : Int) (s : State),
        UserReady f s → c.ctx.Holds s.regs →
        IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc2 x) s =
          (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    rw [henc x]
    have h := hdec false real (to1 x) pc s ready hb
    dsimp only [LoadStoreOrderedKit.btiProg] at h
    rw [← hP x] at h; exact h
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hb : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      rw [henc x]
      have h := hdec true real (to1 x) pc s ready hb
      dsimp only [LoadStoreOrderedKit.btiProg] at h
      rw [← hP x] at h; exact h
    · cases hc

private theorem thenProg_eq (p q : Prog) :
    IsaWitness.Forms.Impl.Prog.thenProg p q = IsaWitness.Std.Prog.thenProg p q := by
  induction p with
  | done => rfl
  | setRegs f fp k ih => exact congrArg (Prog.setRegs f fp) ih
  | bump site k ih => exact congrArg (Prog.bump site) ih
  | skip site k ih => exact congrArg (Prog.skip site) ih
  | peek f k ih => exact congrArg (Prog.peek f) (funext ih)
  | choose site u k ih => exact congrArg (Prog.choose site u) (funext ih)
  | test c t e iht ihe =>
    simp only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.thenProg, iht, ihe]
  | call c k ih => exact congrArg (Prog.call c) (funext ih)
  | raise e => rfl

private theorem rangeFrom_eq {α : Type} (start count : Nat)
    {s1 s2 : Nat → α → (α → Prog) → Prog}
    (hs : ∀ i a k1 k2, (∀ b, k1 b = k2 b) → s1 i a k1 = s2 i a k2)
    (a : α) {k1 k2 : α → Prog} (hk : ∀ b, k1 b = k2 b) :
    IsaWitness.Forms.Impl.RangeTransfer.programFrom start count s1 a k1 =
    IsaWitness.Std.RangeTransfer.programFrom start count s2 a k2 := by
  induction count generalizing start a with
  | zero => exact hk a
  | succ n ih =>
    unfold IsaWitness.Forms.Impl.RangeTransfer.programFrom
      IsaWitness.Std.RangeTransfer.programFrom
    exact hs start a _ _ (fun b => ih (start + 1) b)

private theorem range_eq {α : Type} (count : Nat)
    {s1 s2 : Nat → α → (α → Prog) → Prog}
    (hs : ∀ i a k1 k2, (∀ b, k1 b = k2 b) → s1 i a k1 = s2 i a k2)
    (a : α) {k1 k2 : α → Prog} (hk : ∀ b, k1 b = k2 b) :
    IsaWitness.Forms.Impl.RangeTransfer.program count s1 a k1 =
    IsaWitness.Std.RangeTransfer.program count s2 a k2 :=
  rangeFrom_eq 0 count hs a hk

public def toLane : IsaWitness.Forms.Impl.LdstKit.StructureLaneSize →
    IsaWitness.Std.LdstKit.StructureLaneSize
  | .byte => .byte | .half => .half | .word => .word | .double => .double

public def toSize (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize) :
    IsaWitness.Std.LdstKit.StructureSize :=
  ⟨sz.quad, toLane sz.lane⟩

public def toShape (sh : IsaWitness.Forms.Impl.LdstKit.StructureShape) :
    IsaWitness.Std.LdstKit.StructureShape :=
  ⟨sh.repeats, sh.registers, sh.repeatsPositive, sh.registersPositive⟩

public def toFormat {load : Bool} :
    IsaWitness.Forms.Impl.LdstKit.SingleStructureFormat load →
    IsaWitness.Std.LdstKit.SingleStructureFormat load
  | .lane w idx => .lane (toLane w) ⟨idx.val, by cases w <;> exact idx.isLt⟩
  | .replicate sz => .replicate (toSize sz)

private theorem loadLane_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor) {p q : Prog} (h : p = q) :
    IsaWitness.Forms.Impl.LdstKit.loadStructureLane sz e rt addr acc p =
    IsaWitness.Std.LdstKit.loadStructureLane (toSize sz) e rt addr acc q := by
  subst h; rcases sz with ⟨w, l⟩; cases w <;> cases l <;> (
    unfold IsaWitness.Forms.Impl.LdstKit.loadStructureLane
      IsaWitness.Std.LdstKit.loadStructureLane
    apply congrArg (Prog.peek _); funext cur
    apply congrArg (Prog.call _); funext v
    rw [thenProg_eq]; rfl)

private theorem storeLane_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor) {p q : Prog} (h : p = q) :
    IsaWitness.Forms.Impl.LdstKit.storeStructureLane sz e rt addr acc p =
    IsaWitness.Std.LdstKit.storeStructureLane (toSize sz) e rt addr acc q := by
  subst h; rcases sz with ⟨w, l⟩; cases w <;> cases l <;> rfl

private theorem replicateProg_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (rt : Fin 32) (addr : BitVec 64)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor) {p q : Prog} (h : p = q) :
    IsaWitness.Forms.Impl.LdstKit.replicateProg sz rt addr acc p =
    SimdStructureSingleKit.replicateProgN (toSize sz) rt addr acc q := by
  subst h; rcases sz with ⟨w, l⟩; cases w <;> cases l <;> (
    unfold IsaWitness.Forms.Impl.LdstKit.replicateProg SimdStructureSingleKit.replicateProgN
    apply congrArg (Prog.call _); funext v; rw [thenProg_eq]; rfl)

private theorem elementProg_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (load : Bool) (base : BitVec 64) (acc : IsaWitness.ModelIface.Model.AccessDescriptor)
    (e : Nat) (a : BitVec 64 × Fin 32) {k1 k2 : BitVec 64 × Fin 32 → Prog}
    (hk : ∀ b, k1 b = k2 b) :
    IsaWitness.Forms.Impl.LdstKit.elementProg sz load base acc e a k1 =
    SimdStructureMultKit.elementProg (toSize sz) load base acc e a k2 := by
  unfold IsaWitness.Forms.Impl.LdstKit.elementProg SimdStructureMultKit.elementProg
  have hb : sz.lane.bytes = (toSize sz).lane.bytes := by
    rcases sz with ⟨w, l⟩; cases l <;> rfl
  cases load
  · exact storeLane_eq sz e a.2 (base + a.1) acc (by rw [hb]; exact hk _)
  · exact loadLane_eq sz e a.2 (base + a.1) acc (by rw [hb]; exact hk _)

private theorem structureTransfers_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (sh : IsaWitness.Forms.Impl.LdstKit.StructureShape) (load : Bool) (base : BitVec 64)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor) (rt : Fin 32) (off : BitVec 64)
    {k1 k2 : BitVec 64 → Prog} (hk : ∀ b, k1 b = k2 b) :
    IsaWitness.Forms.Impl.LdstKit.structureTransfers sz sh load base acc rt off k1 =
    SimdStructureMultKit.structureTransfers (toSize sz) (toShape sh) load base acc rt off k2 := by
  unfold IsaWitness.Forms.Impl.LdstKit.structureTransfers SimdStructureMultKit.structureTransfers
  change IsaWitness.Forms.Impl.RangeTransfer.program sh.repeats _ off k1 =
    IsaWitness.Std.RangeTransfer.program sh.repeats _ off k2
  apply range_eq
  · intro r a r1 r2 hr
    unfold IsaWitness.Forms.Impl.LdstKit.structureElements SimdStructureMultKit.structureElements
    have he : sz.elements = (toSize sz).elements := by
      rcases sz with ⟨w, l⟩; cases w <;> cases l <;> rfl
    rw [he]
    apply range_eq
    · intro e a' r1' r2' hr'
      unfold IsaWitness.Forms.Impl.LdstKit.structureRegisters
        SimdStructureMultKit.structureRegisters
      change IsaWitness.Forms.Impl.RangeTransfer.program sh.registers _ _ _ =
        IsaWitness.Std.RangeTransfer.program sh.registers _ _ _
      apply range_eq
      · intro _ c c1 c2 hc
        exact elementProg_eq sz load base acc e c hc
      · intro c; exact hr' c.1
    · exact hr
  · exact hk

public theorem structureExit_eq (rn : BitVec 5) (wb : Option (BitVec 5))
    (base stride : BitVec 64) :
    IsaWitness.Forms.Impl.LdstKit.structureExitProg rn wb base stride =
    IsaWitness.Std.LdstKit.structureExitProg rn wb base stride := by
  cases wb with
  | none => rfl
  | some rm =>
    unfold IsaWitness.Forms.Impl.LdstKit.structureExitProg
      IsaWitness.Std.LdstKit.structureExitProg
    dsimp only; rw [thenProg_eq]; rfl

public theorem structureProg_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (sh : IsaWitness.Forms.Impl.LdstKit.StructureShape) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) :
    IsaWitness.Forms.Impl.LdstKit.structureProg sz sh load rn rt =
    SimdStructureMultKit.structureProg (toSize sz) (toShape sh) load rn rt := by
  unfold IsaWitness.Forms.Impl.LdstKit.structureProg SimdStructureMultKit.structureProg
  congr 1; congr 1; congr 1; funext acc; congr 1; funext base
  exact structureTransfers_eq sz sh load base acc rt 0#64 (fun _ => rfl)

public theorem structurePostProg_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (sh : IsaWitness.Forms.Impl.LdstKit.StructureShape) (rn rm : BitVec 5) (rt : Fin 32) :
    IsaWitness.Forms.Impl.LdstKit.structurePostProg sz sh rn rm rt =
    SimdStructureMultKit.structurePostProg (toSize sz) (toShape sh) rn rm rt := by
  unfold IsaWitness.Forms.Impl.LdstKit.structurePostProg SimdStructureMultKit.structurePostProg
    IsaWitness.Forms.Impl.LdstKit.structureBaseProg IsaWitness.Std.LdstKit.structureBaseProg
  congr 1; congr 1; congr 1; funext acc; congr 1; funext base
  exact structureTransfers_eq sz sh true base acc rt 0#64
    (fun s => structureExit_eq rn (some rm) base s)

public theorem structurePostStoreProg_eq (sz : IsaWitness.Forms.Impl.LdstKit.StructureSize)
    (sh : IsaWitness.Forms.Impl.LdstKit.StructureShape) (rn rm : BitVec 5) (rt : Fin 32) :
    IsaWitness.Forms.Impl.LdstKit.structurePostStoreProg sz sh rn rm rt =
    SimdStructureMultPostKit.structurePostStoreProg (toSize sz) (toShape sh) rn rm rt := by
  unfold IsaWitness.Forms.Impl.LdstKit.structurePostStoreProg
    SimdStructureMultPostKit.structurePostStoreProg
    IsaWitness.Forms.Impl.LdstKit.structureBaseProg IsaWitness.Std.LdstKit.structureBaseProg
  congr 1; congr 1; congr 1; funext acc; congr 1; funext base
  exact structureTransfers_eq sz sh false base acc rt 0#64
    (fun s => structureExit_eq rn (some rm) base s)

public theorem singleStructureProg_eq (load : Bool)
    (fmt : IsaWitness.Forms.Impl.LdstKit.SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) :
    IsaWitness.Forms.Impl.LdstKit.singleStructureProg load fmt rn post rt =
    SimdStructureSingleKit.singleStructureNProg 1 load (toFormat fmt) rn post rt := by
  unfold IsaWitness.Forms.Impl.LdstKit.singleStructureProg
    SimdStructureSingleKit.singleStructureNProg
    IsaWitness.Forms.Impl.LdstKit.structureBaseProg IsaWitness.Std.LdstKit.structureBaseProg
  congr 1; congr 1; congr 1; funext acc; congr 1; funext base
  cases fmt with
  | lane w idx =>
    unfold IsaWitness.Forms.Impl.LdstKit.transferProg SimdStructureSingleKit.transferLoopProg
      IsaWitness.Std.RangeTransfer.program IsaWitness.Std.RangeTransfer.programFrom
      SimdStructureSingleKit.laneStepProg
    cases w <;> cases load <;> (
      dsimp only [toFormat, toLane, toSize, IsaWitness.Std.RangeTransfer.programFrom]
      rw [BitVec.add_zero]
      first
      | exact storeLane_eq _ idx.val rt base acc (structureExit_eq rn post base _)
      | exact loadLane_eq _ idx.val rt base acc (structureExit_eq rn post base _))
  | replicate sz =>
    unfold IsaWitness.Forms.Impl.LdstKit.transferProg SimdStructureSingleKit.transferLoopProg
      IsaWitness.Std.RangeTransfer.program IsaWitness.Std.RangeTransfer.programFrom
      SimdStructureSingleKit.replicateStepProg
    rcases sz with ⟨q, l⟩; cases q <;> cases l <;> (
      dsimp only [toFormat, toLane, toSize, IsaWitness.Std.RangeTransfer.programFrom]
      rw [BitVec.add_zero]
      exact replicateProg_eq _ rt base acc (structureExit_eq rn post base _))

public theorem singleStructureNProg_eq (selem : Nat) (load : Bool)
    (fmt : IsaWitness.Forms.Impl.LdstKit.SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) :
    IsaWitness.Forms.Impl.LdstKit.singleStructureNProg selem load fmt rn post rt =
    SimdStructureSingleKit.singleStructureNProg selem load (toFormat fmt) rn post rt := by
  unfold IsaWitness.Forms.Impl.LdstKit.singleStructureNProg
    SimdStructureSingleKit.singleStructureNProg
    IsaWitness.Forms.Impl.LdstKit.structureBaseProg IsaWitness.Std.LdstKit.structureBaseProg
  congr 1; congr 1; congr 1; funext acc; congr 1; funext base
  cases fmt with
  | lane w idx =>
    unfold IsaWitness.Forms.Impl.LdstKit.transferLoopProg SimdStructureSingleKit.transferLoopProg
    apply range_eq
    · intro _ st k1 k2 hk
      unfold IsaWitness.Forms.Impl.LdstKit.laneStepProg SimdStructureSingleKit.laneStepProg
      cases w <;> cases load
      all_goals first
        | exact storeLane_eq _ idx.val st.2 (base + st.1) acc (hk _)
        | exact loadLane_eq _ idx.val st.2 (base + st.1) acc (hk _)
    · intro st; exact structureExit_eq rn post base st.1
  | replicate sz =>
    unfold IsaWitness.Forms.Impl.LdstKit.transferLoopProg SimdStructureSingleKit.transferLoopProg
    apply range_eq
    · intro _ st k1 k2 hk
      unfold IsaWitness.Forms.Impl.LdstKit.replicateStepProg
        SimdStructureSingleKit.replicateStepProg
      rcases sz with ⟨q, l⟩; cases q <;> cases l <;>
        exact replicateProg_eq _ st.2 (base + st.1) acc (hk _)
    · intro st; exact structureExit_eq rn post base st.1

public theorem bit1_cases (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 := by omega
  rcases h with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

public theorem bit2_cases (v : BitVec 2) : v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases h with h | h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; exact BitVec.eq_of_toNat_eq h

public theorem memorySize_eq (q : BitVec 1) (size : BitVec 2) :
    toSize (IsaWitness.Forms.Impl.Forms.SimdStructure.memorySize q size) =
    SimdStructureMultKit.memorySize q size := by
  rcases bit1_cases q with rfl | rfl <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

public theorem multipleProg_eq (load : Bool) (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (sh1 : Option IsaWitness.Forms.Impl.LdstKit.StructureShape)
    (sh2 : Option IsaWitness.Std.LdstKit.StructureShape)
    (hsh : sh1.map toShape = sh2) :
    IsaWitness.Forms.Impl.Forms.SimdStructure.multipleProg load rt rn size q sh1 =
    SimdStructureMultKit.multipleProg load rt rn size q sh2 := by
  cases sh1 with
  | none => cases hsh; rfl
  | some s1 =>
    cases hsh
    unfold IsaWitness.Forms.Impl.Forms.SimdStructure.multipleProg SimdStructureMultKit.multipleProg
    rw [← memorySize_eq]
    exact structureProg_eq _ s1 load rn _

public theorem multiplePostProg_eq (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (sh1 : Option IsaWitness.Forms.Impl.LdstKit.StructureShape)
    (sh2 : Option IsaWitness.Std.LdstKit.StructureShape) :
    sh1.map toShape = sh2 →
    (match sh1 with
     | none => Prog.raise (fun _ => .Error_Undefined ())
     | some s1 => IsaWitness.Forms.Impl.LdstKit.structurePostProg
         (IsaWitness.Forms.Impl.Forms.SimdStructure.memorySize q size) s1 rn rm
         (IsaWitness.Forms.Impl.Forms.SimdStructure.target rt)) =
    SimdStructureMultPostKit.multiplePostProg rt rn rm size q sh2 := by
  intro hsh
  cases sh1 with
  | none => cases hsh; rfl
  | some s1 =>
    cases hsh
    unfold SimdStructureMultPostKit.multiplePostProg
    rw [← memorySize_eq]
    exact structurePostProg_eq _ s1 rn rm _

public theorem multiplePostStoreProg_eq (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (sh1 : Option IsaWitness.Forms.Impl.LdstKit.StructureShape)
    (sh2 : Option IsaWitness.Std.LdstKit.StructureShape) :
    sh1.map toShape = sh2 →
    (match sh1 with
     | none => Prog.raise (fun _ => .Error_Undefined ())
     | some s1 => IsaWitness.Forms.Impl.LdstKit.structurePostStoreProg
         (IsaWitness.Forms.Impl.Forms.SimdStructure.memorySize q size) s1 rn rm
         (IsaWitness.Forms.Impl.Forms.SimdStructure.target rt)) =
    SimdStructureMultPostKit.multiplePostStoreProg rt rn rm size q sh2 := by
  intro hsh
  cases sh1 with
  | none => cases hsh; rfl
  | some s1 =>
    cases hsh
    unfold SimdStructureMultPostKit.multiplePostStoreProg
    rw [← memorySize_eq]
    exact structurePostStoreProg_eq _ s1 rn rm _

public theorem singleProg1_eq (load : Bool) (rt rn : BitVec 5) (post : Option (BitVec 5))
    (f1 : Option (IsaWitness.Forms.Impl.LdstKit.SingleStructureFormat load))
    (f2 : Option (IsaWitness.Std.LdstKit.SingleStructureFormat load)) :
    f1.map toFormat = f2 →
    (match f1 with
     | none => Prog.raise (fun _ => .Error_Undefined ())
     | some fmt => IsaWitness.Forms.Impl.LdstKit.singleStructureProg load fmt rn post
         (IsaWitness.Forms.Impl.Forms.SimdStructure.target rt)) =
    SimdStructureSingleDecode.singleProgN 1 load rt rn post f2 := by
  intro hf
  cases f1 with
  | none => cases hf; rfl
  | some fmt =>
    cases hf
    exact singleStructureProg_eq load fmt rn post
      (IsaWitness.Forms.Impl.Forms.SimdStructure.target rt)

public theorem singleProgN_eq (selem : Nat) (load : Bool) (rt rn : BitVec 5)
    (post : Option (BitVec 5))
    (f1 : Option (IsaWitness.Forms.Impl.LdstKit.SingleStructureFormat load))
    (f2 : Option (IsaWitness.Std.LdstKit.SingleStructureFormat load)) :
    f1.map toFormat = f2 →
    (match f1 with
     | none => Prog.raise (fun _ => .Error_Undefined ())
     | some fmt => IsaWitness.Forms.Impl.LdstKit.singleStructureNProg selem load fmt rn post
         (IsaWitness.Forms.Impl.Forms.SimdStructure.target rt)) =
    SimdStructureSingleDecode.singleProgN selem load rt rn post f2 := by
  intro hf
  cases f1 with
  | none => cases hf; rfl
  | some fmt =>
    cases hf
    exact singleStructureNProg_eq selem load fmt rn post
      (IsaWitness.Forms.Impl.Forms.SimdStructure.target rt)

public theorem multipleFormat_eq (opc : BitVec 4) (size : BitVec 2) (q : BitVec 1) :
    (IsaWitness.Forms.Impl.Forms.SimdStructure.multipleFormat opc size q).map toShape =
    SimdStructureMultKit.multipleFormat opc size q := by
  unfold IsaWitness.Forms.Impl.Forms.SimdStructure.multipleFormat
    SimdStructureMultKit.multipleFormat
    IsaWitness.Forms.Impl.Forms.SimdStructure.multipleShape
    SimdStructureMultKit.multipleShape
  repeat (first | split | simp [toShape, Option.bind])

public theorem singleStructureFormat_eq (load : Bool) (scale size : BitVec 2) (s q : BitVec 1) :
    (IsaWitness.Forms.Impl.LdstKit.singleStructureFormat load scale size s q).map toFormat =
    SimdStructureSingleDecode.singleStructureFormat load scale size s q := by
  cases load <;>
    unfold IsaWitness.Forms.Impl.LdstKit.singleStructureFormat
      SimdStructureSingleDecode.singleStructureFormat <;>
    repeat (first | contradiction | split | simp [toFormat, toLane, toSize])

end IsaWitness.Release.FormsStep.SimdStructureKit
