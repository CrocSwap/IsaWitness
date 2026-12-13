/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Groups.SVE.S00
public import IsaWitness.ModelIface.Decode.Groups.SVE.S01
public import IsaWitness.ModelIface.Decode.Groups.SVE.S02
public import IsaWitness.ModelIface.Decode.Groups.SVE.S03
public import IsaWitness.ModelIface.Decode.Groups.SVE.S04
public import IsaWitness.ModelIface.Decode.Groups.SVE.S05
public import IsaWitness.ModelIface.Decode.Groups.SVE.S06
public import IsaWitness.ModelIface.Decode.Groups.SVE.S07
public import IsaWitness.ModelIface.Decode.Groups.SVE.S08
public import IsaWitness.ModelIface.Decode.Groups.SVE.S09
public import IsaWitness.ModelIface.Decode.Groups.SVE.S10
public import IsaWitness.ModelIface.Decode.Groups.SVE.S11
public import IsaWitness.ModelIface.Decode.Groups.SVE.S12
public import IsaWitness.ModelIface.Decode.Groups.SVE.S13
public import IsaWitness.ModelIface.Decode.Groups.SVE.S14
public import IsaWitness.ModelIface.Decode.Groups.SVE.S15
public import IsaWitness.ModelIface.Decode.Groups.SVE.S16
public import IsaWitness.ModelIface.Decode.Groups.SVE.S17
public import IsaWitness.ModelIface.Decode.Groups.SVE.S18
public import IsaWitness.ModelIface.Decode.Groups.SVE.S19
public import IsaWitness.ModelIface.Decode.Groups.SVE.S20
public import IsaWitness.ModelIface.Decode.Groups.SVE.S21
public import IsaWitness.ModelIface.Decode.Groups.SVE.S22
public import IsaWitness.ModelIface.Decode.Groups.SVE.S23
public import IsaWitness.ModelIface.Decode.Groups.SVE.S24
public import IsaWitness.ModelIface.Decode.Groups.SVE.S25
public import IsaWitness.ModelIface.Decode.Groups.SVE.S26
public import IsaWitness.ModelIface.Decode.Groups.SVE.S27
public import IsaWitness.ModelIface.Decode.Groups.SVE.S28
public import IsaWitness.ModelIface.Decode.FallThrough

@[expose] public section

/-! Scratch (D776): SVE as an ordered route catalog, and its fall-through. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode
set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.Groups.SVE

theorem decodeSegments {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (__DecodeA64_SVE (real := real) pc word : SailM Unit) =
      runSegments (__DecodeA64_SVE__seg28 pc word)
        [__DecodeA64_SVE__seg0 (real := real) pc word,
         __DecodeA64_SVE__seg1 (real := real) pc word,
         __DecodeA64_SVE__seg2 (real := real) pc word,
         __DecodeA64_SVE__seg3 (real := real) pc word,
         __DecodeA64_SVE__seg4 (real := real) pc word,
         __DecodeA64_SVE__seg5 pc word,
         __DecodeA64_SVE__seg6 pc word,
         __DecodeA64_SVE__seg7 pc word,
         __DecodeA64_SVE__seg8 pc word,
         __DecodeA64_SVE__seg9 pc word,
         __DecodeA64_SVE__seg10 (real := real) pc word,
         __DecodeA64_SVE__seg11 pc word,
         __DecodeA64_SVE__seg12 pc word,
         __DecodeA64_SVE__seg13 pc word,
         __DecodeA64_SVE__seg14 pc word,
         __DecodeA64_SVE__seg15 pc word,
         __DecodeA64_SVE__seg16 pc word,
         __DecodeA64_SVE__seg17 (real := real) pc word,
         __DecodeA64_SVE__seg18 pc word,
         __DecodeA64_SVE__seg19 pc word,
         __DecodeA64_SVE__seg20 pc word,
         __DecodeA64_SVE__seg21 pc word,
         __DecodeA64_SVE__seg22 pc word,
         __DecodeA64_SVE__seg23 pc word,
         __DecodeA64_SVE__seg24 pc word,
         __DecodeA64_SVE__seg25 pc word,
         __DecodeA64_SVE__seg26 pc word,
         __DecodeA64_SVE__seg27 pc word] := by
  rfl

noncomputable def blocks {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List (List Arm) :=
  [S00.entries (real := real) pc word,
   S01.entries (real := real) pc word,
   S02.entries (real := real) pc word,
   S03.entries (real := real) pc word,
   S04.entries (real := real) pc word,
   S05.entries pc word,
   S06.entries pc word,
   S07.entries pc word,
   S08.entries pc word,
   S09.entries pc word,
   S10.entries (real := real) pc word,
   S11.entries pc word,
   S12.entries pc word,
   S13.entries pc word,
   S14.entries pc word,
   S15.entries pc word,
   S16.entries pc word,
   S17.entries (real := real) pc word,
   S18.entries pc word,
   S19.entries pc word,
   S20.entries pc word,
   S21.entries pc word,
   S22.entries pc word,
   S23.entries pc word,
   S24.entries pc word,
   S25.entries pc word,
   S26.entries pc word,
   S27.entries pc word]

def catalog : List (List Route) :=
  [S00.routes,
   S01.routes,
   S02.routes,
   S03.routes,
   S04.routes,
   S05.routes,
   S06.routes,
   S07.routes,
   S08.routes,
   S09.routes,
   S10.routes,
   S11.routes,
   S12.routes,
   S13.routes,
   S14.routes,
   S15.routes,
   S16.routes,
   S17.routes,
   S18.routes,
   S19.routes,
   S20.routes,
   S21.routes,
   S22.routes,
   S23.routes,
   S24.routes,
   S25.routes,
   S26.routes,
   S27.routes]

theorem blocks_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (blocks (real := real) pc word).map (List.map Arm.route) = catalog := by
  rfl

/-- **SVE fall-through.** Every route of every segment (the terminal one included) rejects the word:
terminal fallback. -/
theorem fallThrough {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) (s : State)
    (rejects : ∀ routes ∈ catalog, ∀ r ∈ routes, r.guard.test word = false)
    (rejectsLast : ∀ r ∈ S28.routes, r.guard.test word = false) :
    (__DecodeA64_SVE (real := real) pc word : SailM Unit) s = terminalFallback s := by
  rw [decodeSegments]
  simp only [S00.exactSegment, S01.exactSegment, S02.exactSegment, S03.exactSegment,
      S04.exactSegment, S05.exactSegment, S06.exactSegment, S07.exactSegment, S08.exactSegment,
      S09.exactSegment, S10.exactSegment, S11.exactSegment, S12.exactSegment, S13.exactSegment,
      S14.exactSegment, S15.exactSegment, S16.exactSegment, S17.exactSegment, S18.exactSegment,
      S19.exactSegment, S20.exactSegment, S21.exactSegment, S22.exactSegment, S23.exactSegment,
      S24.exactSegment, S25.exactSegment, S26.exactSegment, S27.exactSegment]
  refine (FallThrough.runSegments_rejects _ word (blocks (real := real) pc word) s ?_).trans ?_
  · intro arms inside a member
    exact rejects _ (by
      rw [← blocks_routes (real := real) pc word]; exact List.mem_map.2 ⟨arms, inside, rfl⟩) a.route
      (List.mem_map.2 ⟨a, member, rfl⟩)
  rw [S28.exactSegment, runTerminal_eq]
  refine FallThrough.runSegments_rejects _ word [S28.entries pc word] s ?_
  intro arms inside a member
  simp only [List.mem_singleton] at inside
  subst inside
  exact rejectsLast a.route
    (by rw [← S28.entries_routes pc word]; exact List.mem_map.2 ⟨a, member, rfl⟩)

end IsaWitness.ModelIface.Decode.Groups.SVE
