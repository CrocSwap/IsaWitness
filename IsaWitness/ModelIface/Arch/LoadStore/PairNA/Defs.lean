/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.LoadStore.PairDecode

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: non-temporal pairs (LDNP, STNP)

`execute_aarch64_instrs_memory_pair_general_no_alloc` (draws 4447-4449, a non-temporal access
descriptor): the load
reads one paired access with FEAT_LSE2, otherwise two; the store always writes two. The decodes fix
`wback` and
`postindex` false, so the tail is the SPE sample alone.

* `pairLoadNA_run` / `pairStoreNA_run`: the execute as `pairLoadNAProg` / `pairStoreNAProg`.
* `pairDecodeNA_run`: the decode (LDPOVERLAP 1197, the datasize assertion, end of decode) as
`ldpOverlap`.
* Reads under `ldstReads`; effects as `PFx`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

omit hMF in
/-- A non-temporal pair load (offset addressing, no writeback). -/
def pairLoadNAProg (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool) : Prog :=
  .bump 4447 <| .bump 4448 <| .bump 4449 <|
  accGPRProg .MemOp_LOAD true false tc fun acc =>
  baseProg Rn fun base =>
  .test (fun s => featureAt s.regs .FEAT_LSE2)
    (.call (fun _ => .mem (.readP (base + offset) (pbytes2 dsz) acc true)) fun full =>
      bigEndProg fun be =>
        setPair dsz false rtU Rt Rt2 (halves dsz be (Sail.BitVec.castWidth full)).1
          (halves dsz be (Sail.BitVec.castWidth full)).2 speTail)
    (.call (fun _ => .mem (.read (BitVec.addInt (base + offset) 0) (pbytes dsz) acc)) fun d1 =>
     .call (fun _ => .mem (.read (BitVec.addInt (base + offset) (pbytes dsz)) (pbytes dsz) acc)) fun
         d2 =>
      setPair dsz false rtU Rt Rt2 (Sail.BitVec.castWidth (Sail.BitVec.castWidth d1 : BitVec (dsz /
          8 * 8)))
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth d2 : BitVec (dsz / 8 * 8))) speTail)

omit hMF in
/-- A non-temporal pair store (offset addressing, no writeback): always two single writes. -/
def pairStoreNAProg (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool) : Prog
    :=
  .bump 4447 <| .bump 4448 <| .bump 4449 <|
  accGPRProg .MemOp_STORE true false tc fun acc =>
  baseProg Rn fun base =>
  storeDataProg dsz Rt (rtU && Rt.toNat == Rn.toNat) fun d1 =>
  storeDataProg dsz Rt2 (rtU && Rt2.toNat == Rn.toNat) fun d2 =>
  .call (fun _ => .mem (.write (BitVec.addInt (base + offset) 0) (pbytes dsz) acc
                    (Sail.BitVec.castWidth d1))) fun _ =>
  .call (fun _ => .mem (.write (BitVec.addInt (base + offset) (pbytes dsz)) (pbytes dsz) acc
      (Sail.BitVec.castWidth d2))) fun _ =>
    speTail

macro "pairna_store_mem" : tactic => `(tactic| (
  simp only [pbytes, bind_assoc, Bool.not_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine call_bind _ _ _ _ _ rfl (fun v1 s1 hres => ?_)
  refine call_bind _ _ _ _ _ rfl (fun v2 s2 hres2 => ?_)
  exact speTail_run _))

/-! ## Decode -/

omit hMF in
/-- A non-temporal pair decode from the overlap check on (model text): LDPOVERLAP, the datasize
assertion, the end
of decode and the execute `m rt_unknown`. -/
def pairDecodeNA (ovLDP : Bool) (msg3 msg4 : String) (dsOk : Bool) (m : Bool → SailM Unit) : SailM
    Unit := do
  let rt_unknown ← ldpBlock ovLDP msg3
  ArmFull.assert dsOk msg4
  (__ArmCertEndOfDecode ())
  m rt_unknown

end
end IsaWitness.Std.LdstKit
