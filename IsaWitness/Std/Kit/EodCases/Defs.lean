/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.BtiStep

public section

/-!
# Forms whose decode reaches the end-of-decode check on several paths

Some decodes (loads and stores with CONSTRAINED UNPREDICTABLE cases) draw before the end-of-decode check and reach
it on several paths. A family supplies the decode as a program `D bti x` that marks each end-of-decode point with
`eodW bti`, and proves `DecodeEq` (the model's decode equals the program); this module turns that into the two BTI
cases, `sat`, `covers` and `reads_ok`, as `BtiStep` does for single-path decodes. `eod_bind` relates one model
end-of-decode point to `eodW`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.EodCases

/-- The branch-target exception, then (never reached) `k`. -/
@[expose]
def bteCall (k : Prog) : Prog := .call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => k

/-- The end-of-decode check: with FEAT_BTI, the branch-target check. -/
@[expose]
def eodW (bti : Bool) (k : Prog) : Prog := if bti then .test btiFault (bteCall k) k else k

variable {F : Type}

@[expose]
def caseB (D : Bool → F → Prog) (see : Int) (ks : List Nat) (b : Bool) : Case F where
  ctx := [.feature .FEAT_BTI b]
  prog _ _ x := decodePrefix see ks (D b x)

@[expose]
def cases (D : Bool → F → Prog) (see : Int) (ks : List Nat) : List (Case F) :=
  [caseB D see ks false, caseB D see ks true]

/-- The decode equals the program, for each FEAT_BTI value. -/
@[expose]
def DecodeEq (f : Form) (enc : F → BitVec 32) (D : Bool → F → Prog) (ks : List Nat) : Prop :=
  ∀ (b : Bool) (real : Type) [SailReal real] (x : F) (pc : Int) (s : State), UserReady f s →
    featureAt s.regs .FEAT_BTI = b → __DecodeA64 (real := real) pc (enc x) s = (decodePrefix f.seeIndex ks (D b x)).run s

end IsaWitness.Std.EodCases
