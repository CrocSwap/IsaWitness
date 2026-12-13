/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting
public import IsaWitness.ModelIface.Decode.FixedBits

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.Std

@[expose] public section

theorem sliceResult_sound {n lo : Nat} {word mask value : BitVec 32}
    (tag : BitVec n) (pinned : word &&& mask = value) {answer : Bool}
    (result : sliceResult lo tag mask value = some answer) :
    (word.extractLsb' lo n == tag) = answer := by
  dsimp only [sliceResult] at result
  split at result
  · rename_i allFixed
    have fixed := sliceOfMask pinned (beq_iff_eq.mp allFixed)
    simpa only [fixed, Option.some.injEq] using result
  · split at result
    · rename_i contradicts
      have different : (word.extractLsb' lo n == tag) = false := by
        apply Bool.eq_false_iff.mpr
        intro eq
        have slicePinned := congrArg (fun w : BitVec 32 => w.extractLsb' lo n) pinned
        rw [BitVec.extractLsb'_and, beq_iff_eq.mp eq] at slicePinned
        have mismatch : tag &&& mask.extractLsb' lo n ≠ value.extractLsb' lo n := by
          simpa using contradicts
        exact mismatch slicePinned
      have isFalse : false = answer := Option.some.inj result
      exact different.trans isFalse
    · cases result

theorem knownAnd_sound {l r : Bool} {a b : Option Bool}
    (hl : known l a) (hr : known r b) : known (l && r) (knownAnd a b) := by
  cases a with
  | none => cases b with
    | none => simp [known, knownAnd]
    | some b => cases b <;> simp_all [known, knownAnd]
  | some a => cases b with
    | none => cases a <;> simp_all [known, knownAnd]
    | some b => cases a <;> cases b <;> simp_all [known, knownAnd]

theorem knownOr_sound {l r : Bool} {a b : Option Bool}
    (hl : known l a) (hr : known r b) : known (l || r) (knownOr a b) := by
  cases a with
  | none => cases b with
    | none => simp [known, knownOr]
    | some b => cases b <;> simp_all [known, knownOr]
  | some a => cases b with
    | none => cases a <;> simp_all [known, knownOr]
    | some b => cases a <;> cases b <;> simp_all [known, knownOr]

theorem Guard.determine_sound (g : Guard) {word mask value : BitVec 32}
    (pinned : word &&& mask = value) {answer : Bool}
    (result : g.determine mask value = some answer) : g.test word = answer := by
  induction g generalizing answer with
  | slice _ _ tag => exact sliceResult_sound tag pinned result
  | both l r il ir => exact knownAnd_sound (fun _ => il) (fun _ => ir) answer result
  | either l r il ir => exact knownOr_sound (fun _ => il) (fun _ => ir) answer result
  | invert g ih =>
    cases h : g.determine mask value with
    | none => simp [Guard.determine, h] at result
    | some flag =>
      have e := ih h
      simp only [Guard.determine, h, Option.map_some, Option.some.injEq] at result
      simp only [Guard.test, e, result]

-- CORE: a checked single-bit extraction is the width-one slice used by a guard.
theorem singletonSlice (word : BitVec 32) (bit : Nat) (inside : bit < 32) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access word
        bit]) = word.extractLsb' bit 1 := by
  rw [singletonAccess word bit inside]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have zero : i = 0 := by omega
  subst i
  simp

-- CORE: a pinned slice determines exactly its corresponding masked word bits.
theorem maskOfSlice {word : BitVec 32} {lo width : Nat} {tag : BitVec width}
    (matched : word.extractLsb' lo width = tag) :
    word &&& ((BitVec.allOnes width).setWidth 32 <<< lo) = (tag.setWidth 32 <<< lo) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have withinWord : i - lo < 32 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, withinWord, decide_true, Bool.true_and]
  by_cases earlier : i < lo
  · simp [earlier]
  by_cases inSlice : i - lo < width
  · have atSource : lo + (i - lo) = i := by omega
    have found := congrArg (fun bits : BitVec width => bits.getLsbD (i - lo)) matched
    simp only [BitVec.getLsbD_extractLsb', inSlice, decide_true, Bool.true_and, atSource] at found
    simp [earlier, inSlice, found]
  · have after : width ≤ i - lo := by omega
    simp [earlier, inSlice, BitVec.getLsbD_of_ge tag (i - lo) after]

theorem runSegment_select (word : BitVec 32) (arms : List Arm) (s : State) :
    runSegment word arms s =
      match arms.find? (fun arm => arm.route.matches word (Register.SEE.get s.regs)) with
      | some arm => runArm arm s
      | none => .ok true s := by
  induction arms with
  | nil => rfl
  | cons arm arms ih =>
    by_cases wordGuard : arm.route.guard.test word = true <;>
      by_cases seeGuard : (Register.SEE.get s.regs <b arm.route.see) = true <;>
      simp only [runSegment, Route.matches, wordGuard, seeGuard, ih,
        List.find?_cons, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
            PreSail.writeReg_apply,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, runArm] <;>
      first | rfl | cases arm.execute { s with regs := Register.SEE.set arm.route.see s.regs
          } <;> rfl

theorem Route.skipped_sound {r : Route} {word mask value : BitVec 32} {floor : Option Int}
    {excluded : List Guard} {seen : Int} (pinned : word &&& mask = value)
    (lower : FromFloor floor seen) (rejects : Rejects word excluded)
    (skipped : r.skipped mask value floor excluded = true) : r.matches word seen = false := by
  by_cases excludedGuard : r.guard ∈ excluded
  · simp [Route.matches, rejects _ excludedGuard]
  by_cases rejectsByMask : r.guard.determine mask value = some false
  · simp [Route.matches, r.guard.determine_sound pinned rejectsByMask]
  · have floorSkips : (floor.any fun n => r.see ≤ n) = true := by
      simpa [Route.skipped, rejectsByMask, excludedGuard] using skipped
    cases floor with
    | none => simp at floorSkips
    | some n =>
      have after : n ≤ seen := lower n rfl
      have atMost : r.see ≤ n := by simpa using floorSkips
      have h : (seen <b r.see) = false := decide_eq_false (by omega)
      simp [Route.matches, h]

theorem runSegment_skip {word mask value : BitVec 32} (arms : List Arm) (s : State) (floor : Option
    Int)
    (pinned : word &&& mask = value) (lower : FromFloor floor (Register.SEE.get s.regs))
    (excluded : List Guard) (rejects : Rejects word excluded)
    (skipped : skipSegment (arms.map Arm.route) mask value floor excluded = true) :
    runSegment word arms s = .ok true s := by
  rw [runSegment_select]
  induction arms with
  | nil => rfl
  | cons arm arms ih =>
    have both : arm.route.skipped mask value floor excluded = true ∧
        skipSegment (arms.map Arm.route) mask value floor excluded = true := by
      simpa [skipSegment] using skipped
    have mismatch := arm.route.skipped_sound pinned lower rejects both.1
    simp only [List.find?_cons, mismatch]
    exact ih both.2

theorem runSegment_take {word mask value : BitVec 32} (arms : List Arm) (s : State)
    (floor : Option Int) (target : Int) (pinned : word &&& mask = value)
    (lower : FromFloor floor (Register.SEE.get s.regs)) (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (selects : selectTarget mask value floor target excluded (arms.map Arm.route) = true) :
    runSegment word arms s =
      match arms.find? (fun arm => arm.route.see == target) with
      | some arm => runArm arm s
      | none => .ok true s := by
  rw [runSegment_select]
  induction arms with
  | nil => simp [selectTarget] at selects
  | cons arm arms ih =>
    by_cases here : arm.route.see = target
    · have yes : arm.route.guard.determine mask value = some true := by
        simpa [selectTarget, here] using selects
      have seenBelow : (Register.SEE.get s.regs <b arm.route.see) = true := by
        rw [here]
        exact decide_eq_true ready
      have test : arm.route.matches word (Register.SEE.get s.regs) = true := by
        simp only [Route.matches, arm.route.guard.determine_sound pinned yes, seenBelow,
            Bool.and_self]
      have targetEq : (arm.route.see == target) = true := beq_iff_eq.mpr here
      simp only [List.find?_cons, test, targetEq]
    · have pair : arm.route.skipped mask value floor excluded = true ∧
          selectTarget mask value floor target excluded (arms.map Arm.route) = true := by
        simpa [selectTarget, here] using selects
      have mismatch := arm.route.skipped_sound pinned lower rejects pair.1
      have notHere : (arm.route.see == target) = false := by
        apply Bool.eq_false_iff.mpr
        intro accepted
        exact here (beq_iff_eq.mp accepted)
      simp only [List.find?_cons, mismatch, notHere]
      exact ih pair.2

-- CORE: the SIMD data-processing class fixes bits 27 through 25.
theorem restrictTop {word mask value : BitVec 32} (pinned : word &&& mask = value)
    (included : mask &&& topMask = topMask) (selected : value &&& topMask = topMask) :
    word &&& topMask = topMask := by
  calc
    word &&& topMask = word &&& (mask &&& topMask) := by rw [included]
    _ = (word &&& mask) &&& topMask := (BitVec.and_assoc _ _ _).symm
    _ = topMask := by rw [pinned, selected]

theorem decodeTop {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32)
    (top : word &&& topMask = topMask) :
    (__DecodeA64 (real := real) pc word : SailM Unit) =
      __DecodeA64_DataProcFPSIMD (real := real) pc word := by
  have z : (word.extractLsb' 25 4 == 0#4) = false :=
    Guard.determine_sound (.slice 25 4 0#4) top (by decide +kernel)
  have one : (word.extractLsb' 25 4 == 1#4) = false :=
    Guard.determine_sound (.slice 25 4 1#4) top (by decide +kernel)
  have two : (word.extractLsb' 25 4 == 2#4) = false :=
    Guard.determine_sound (.slice 25 4 2#4) top (by decide +kernel)
  have three : (word.extractLsb' 25 4 == 3#4) = false :=
    Guard.determine_sound (.slice 25 4 3#4) top (by decide +kernel)
  have imm : (word.extractLsb' 26 3 == 4#3) = false :=
    Guard.determine_sound (.slice 26 3 4#3) top (by decide +kernel)
  have branch : (word.extractLsb' 26 3 == 5#3) = false :=
    Guard.determine_sound (.slice 26 3 5#3) top (by decide +kernel)
  have load : (word.extractLsb' 25 1 == 0#1) = false :=
    Guard.determine_sound (.slice 25 1 0#1) top (by decide +kernel)
  have reg : (word.extractLsb' 25 3 == 5#3) = false :=
    Guard.determine_sound (.slice 25 3 5#3) top (by decide +kernel)
  simp only [__DecodeA64, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq,
    Nat.reduceSub, Nat.reduceAdd, z, one, two, three, imm, branch, load, reg, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

theorem runSegments_skip (tail : SailM Unit) (segments : List (SailM Bool)) (s : State)
    (skips : ∀ segment ∈ segments, segment s = .ok true s) :
    runSegments tail segments s = tail s := by
  induction segments with
  | nil => rfl
  | cons segment rest ih =>
    simp only [runSegments, bind, EStateM.bind, skips segment List.mem_cons_self, ↓reduceIte]
    exact ih (fun next hn => skips next (List.mem_cons_of_mem _ hn))

theorem runSegments_take (tail : SailM Unit) (before after : List (SailM
    Bool)) (selected : SailM Bool)
    (arm : Arm) (s : State)
    (skips : ∀ segment ∈ before, segment s = .ok true s) (chosen : selected s = runArm arm s) :
    runSegments tail (before ++ selected :: after) s =
      arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } := by
  induction before with
  | nil =>
    simp only [List.nil_append, runSegments, bind, EStateM.bind, chosen, runArm]
    cases arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } <;> rfl
  | cons segment rest ih =>
    simp only [List.cons_append, runSegments, bind, EStateM.bind, skips segment List.mem_cons_self,
      ↓reduceIte]
    exact ih (fun next hn => skips next (List.mem_cons_of_mem _ hn))

theorem runTerminal_eq (word : BitVec 32) (arms : List Arm) :
    runTerminal word arms = runSegments terminalFallback [runSegment word arms] := by
  funext s
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    by_cases wordGuard : arm.route.guard.test word = true <;>
      by_cases seeGuard : (Register.SEE.get s.regs <b arm.route.see) = true <;>
      simp only [runTerminal, runSegments, runSegment, wordGuard, seeGuard, bind, EStateM.bind,
        pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply, Bool.false_eq_true,
        ↓reduceIte] <;>
      first
      | exact ih
      | rfl
      | cases arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } <;> rfl

theorem runSegments_snoc (tail : SailM Unit) (before : List (SailM Bool)) (last : SailM Bool) :
    runSegments (runSegments tail [last]) before = runSegments tail (before ++ [last]) := by
  induction before with
  | nil => rfl
  | cons segment rest ih =>
    rw [List.cons_append]
    change EStateM.bind segment (fun skip => if skip then runSegments (runSegments tail
        [last]) rest else pure ()) =
      EStateM.bind segment (fun skip => if skip then runSegments tail (rest ++ [last]) else pure ())
    rw [ih]


theorem findCertifiedSegment {word mask value : BitVec 32} (blocks : List (List Arm))
    (index : Nat) (inside : index < blocks.length) (tail : SailM Unit) (s : State)
    (floor : Option Int) (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (lower : FromFloor floor (Register.SEE.get s.regs)) (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (certificate : certifiedSegment (blocks.map (List.map
        Arm.route)) index mask value floor target excluded = true)
    (winner : blocks[index].find? (fun row => row.route.see == target) = some arm) :
    runSegments tail (blocks.map (runSegment word)) s =
      arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } := by
  have splitCertificate :
      ((blocks.map (List.map Arm.route)).take index).all
        (fun segment => skipSegment segment mask value floor excluded) = true ∧
      selectTarget mask value floor target excluded (blocks[index].map Arm.route) = true := by
    simpa [certifiedSegment, List.getElem?_eq_getElem inside] using certificate
  have selected := runSegment_take blocks[index] s floor target pinned lower ready excluded rejects
      splitCertificate.2
  rw [winner] at selected
  have parts : blocks = blocks.take index ++ blocks[index] :: blocks.drop (index + 1) := by
    rw [← List.drop_eq_getElem_cons inside, List.take_append_drop]
  have modelParts := congrArg (List.map (runSegment word)) parts
  rw [modelParts, List.map_append, List.map_cons]
  apply runSegments_take _ _ _ _ _ _ _ selected
  intro segment hmem
  obtain ⟨block, before, rfl⟩ := List.mem_map.mp hmem
  have inRoutes : block.map Arm.route ∈ (blocks.map (List.map Arm.route)).take index := by
    rw [← List.map_take]
    exact List.mem_map.mpr ⟨block, before, rfl⟩
  have proof := List.all_eq_true.mp splitCertificate.1 _ inRoutes
  exact runSegment_skip block s floor pinned lower excluded rejects proof



end

end IsaWitness.ModelIface.Decode.SimdRouting
