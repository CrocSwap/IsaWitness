/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: general-register pairs (LDP, STP, LDPSW, LDNP, STNP)

`execute_aarch64_instrs_memory_pair_general_post_idx`: with FEAT_LSE2 (and not LDPSW) one paired
access of
`2 * dbytes` (`readP`/`writeP`), the halves ordered by `BigEndian`; otherwise two accesses.

* `bigEndian_run`: the EL0 `BigEndian` (draw 739, the EL0 regime's draws, then `SCTLR.E0E`), as
`bigEndProg`.
* `pairLoad_run` / `pairStore_run`: the execute as `pairLoadProg` / `pairStoreProg` (32/64-bit and
LDPSW; SP or
  X base; offset, pre- and post-index; UNKNOWN data `rtU`, site 6). The register writes are
  `pairTail_run`, the
  store data `pairData_run`; the paired store keeps EL0 by `memSet1_ok_el0` (`PairFrames`).
* `pairLoadProg_reads` / `pairStoreProg_reads` and `pairLoadProg_fx` / `pairStoreProg_fx` (`PFx`:
the kit's writes,
  `gprPairCalls` = `ldstCalls` plus `readP`/`writeP`, `gprPairChoices` = `ldstChoices` plus
  LDPOVERLAP 1197). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section


omit hMF in
def bigEndState (s : State) : State := bumpState 667 (skipState (regime0Sites s.regs) (bumpState 739
    s))

omit hMF in
/-- `BigEndian` as a program: its draw, the EL0 regime's draws, then `bigEnd`. -/
def bigEndProg (k : Bool → Prog) : Prog :=
  .bump 739 <| .skip (fun r => regime0Sites r) <| .bump 667 <| .peek bigEnd k

omit hMF in
/-- The halves of a paired read (model text): `(data1, data2)`. -/
def halves (dsz : Nat) (be : Bool) (full : BitVec (2 * dsz)) : BitVec dsz × BitVec dsz :=
  if be then
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked (((2 : Int) * dsz) -
        1)) dsz),
     Sail.BitVec.castWidth (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked ((dsz : Int) - 1))
         0))
  else
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked ((dsz : Int) - 1))
        0),
     Sail.BitVec.castWidth (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked (((2 : Int) * dsz) -
         1)) dsz))

omit hMF in
/-- The value written to `X[t]` by a pair load: sign-extended (LDPSW) or zero-extended. -/
def pval {dsz : Nat} (signed : Bool) (v : BitVec dsz) : BitVec 64 :=
  if signed then sign_extend v 64 else Sail.BitVec.zeroExtend v 64

omit hMF in
/-- The register writes of a pair load (UNKNOWN data on `rtU`, site 6 twice), then `k`. -/
def setPair (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5) (d1 d2 : BitVec dsz) (k : Prog) :
    Prog :=
  if rtU then
    .choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) fun u1 =>
    .choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) fun u2 =>
      setX Rt (pval signed (Sail.BitVec.castWidth u1 : BitVec dsz))
        (setX Rt2 (pval signed (Sail.BitVec.castWidth u2 : BitVec dsz)) k)
  else setX Rt (pval signed d1) (setX Rt2 (pval signed d2) k)

omit hMF in
/-- The per-register byte count, as the model writes it. -/
def pbytes (dsz : Nat) : Nat := Sail.Int.toNatChecked ((dsz : Int).ediv 8)

omit hMF in
/-- The paired access size, as the model writes it. -/
def pbytes2 (dsz : Nat) : Nat := Sail.Int.toNatChecked (2 * (pbytes dsz : Int))

omit hMF in
/-- A general pair load. -/
def pairLoadProg (dsz : Nat) (signed : Bool) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb
    wbU rtU tc : Bool) :
    Prog :=
  .bump 4456 <| .bump 4457 <| .bump 4458 <|
  accGPRProg .MemOp_LOAD false false tc fun acc =>
  baseProg Rn fun base =>
  .test (fun s => featureAt s.regs .FEAT_LSE2 && !signed)
    (.call (fun _ => .mem (.readP (if !post then base + offset else base) (pbytes2 dsz) acc true))
        fun full =>
      bigEndProg fun be =>
        setPair dsz signed rtU Rt Rt2 (halves dsz be (Sail.BitVec.castWidth full)).1
          (halves dsz be (Sail.BitVec.castWidth full)).2 (wbTail Rn wb wbU (base + offset)))
    (.call (fun _ => .mem (.read (BitVec.addInt (if !post then base + offset else base) 0) (pbytes
                       dsz) acc)) fun d1 =>
     .call (fun _ =>
         .mem (.read (BitVec.addInt (if !post then base + offset else base) (pbytes dsz))
        (pbytes dsz) acc)) fun d2 =>
      setPair dsz signed rtU Rt Rt2 (Sail.BitVec.castWidth (Sail.BitVec.castWidth d1 : BitVec (dsz /
          8 * 8)))
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth d2 : BitVec (dsz / 8 * 8))) (wbTail Rn wb wbU
            (base + offset)))

end

omit hMF in
/-- The paired store data (model text): `data1 ++ data2` ordered by endianness. -/
def pairFull (dsz : Nat) (be : Bool) (d1 d2 : BitVec dsz) : BitVec (2 * dsz) :=
  if be then Sail.BitVec.castWidth (d1 +++ d2) else Sail.BitVec.castWidth (d2 +++ d1)

omit hMF in
/-- A general pair store. -/
def pairStoreProg (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc :
    Bool) : Prog :=
  .bump 4456 <| .bump 4457 <| .bump 4458 <|
  accGPRProg .MemOp_STORE false false tc fun acc =>
  baseProg Rn fun base =>
  storeDataProg dsz Rt (rtU && Rt.toNat == Rn.toNat) fun d1 =>
  storeDataProg dsz Rt2 (rtU && Rt2.toNat == Rn.toNat) fun d2 =>
  .test (fun s => featureAt s.regs .FEAT_LSE2)
    (.bump 4459 <| bigEndProg fun be =>
      .call (fun _ => .mem (.writeP (if !post then base + offset else base) (pbytes2 dsz) acc true
          (Sail.BitVec.castWidth (pairFull dsz be d1 d2)))) fun _ =>
        wbTail Rn wb wbU (base + offset))
    (.call (fun _ =>
        .mem (.write (BitVec.addInt (if !post then base + offset else base) 0) (pbytes dsz) acc
        (Sail.BitVec.castWidth d1))) fun _ =>
     .call (fun _ => .mem (.write (BitVec.addInt (if !post then base + offset else base) (pbytes
                       dsz)) (pbytes dsz) acc
        (Sail.BitVec.castWidth d2))) fun _ =>
      wbTail Rn wb wbU (base + offset))

/-! ## Effects: the kit's lists plus the paired accesses and the LDPOVERLAP choice -/

omit hMF in
def gprPairCalls : List CallKind := [.read, .readP, .write, .writeP, .spAlignmentFault,
    .branchTargetException]

omit hMF in
def gprPairChoices : List Nat := [769, 6, 1208, 1209, 1197]

omit hMF in
/-- The list-valued effect facts of a pair program. -/
structure PFx (p : Prog) : Prop where
  w : p.Writes ldstWrites
  c : p.Calls gprPairCalls
  k : p.ChoiceSites gprPairChoices

end IsaWitness.Std.LdstKit
