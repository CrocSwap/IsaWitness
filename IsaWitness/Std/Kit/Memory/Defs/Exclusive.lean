/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.Atomic

@[expose] public section

/-!
# LOAD/STORE kit: Single-register Exclusives (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`)

Provides:
* `exclLoadSingleProg` / `exclLoadSingle_run`: covers all 6 single-register exclusive loads (`LDXR`, `LDXRB`, `LDXRH`, `LDAXR`, `LDAXRB`, `LDAXRH`).
* `exclStoreSingleProg` / `exclStoreSingle_run`: covers all 6 single-register exclusive stores (`STXR`, `STXRB`, `STXRH`, `STLXR`, `STLXRB`, `STLXRH`),
  including `rn_unknown` / `rt_unknown` CONSTRAINED UNPREDICTABLE variants.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

def exclArBit (acqrel : Bool) : BitVec 1 :=
  if acqrel then 1#1 else 0#1

/-- Helper for `if SPESampleInFlight then SPESetDataVirtualAddress addr else pure ()`. -/
def speSetDataVATail (addr : BitVec 64) (k : Prog) : Prog :=
  .test (fun s => Register.SPESampleInFlight.get s.regs)
    (.call (fun _ => .profile (.speSetDataVA addr)) fun _ => k)
    k

/-! ## Single-register Exclusive Loads (`LDXR*`, `LDAXR*`) -/

def exclLoadSingleProg (acqrel : Bool) (dsz regsize : Nat) (Rn Rt : BitVec 5) : Prog :=
  .bump 4435 <| .bump 4436 <|
  accExLDSTProg .MemOp_LOAD acqrel (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.setExclusive addr (dbytes dsz))) fun _ =>
  .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (speExtendedTail (exclArBit acqrel) 1#1 0#1 true)

/-! ## Single-register Exclusive Stores (`STXR*`, `STLXR*`) -/

def exclBaseProg (Rn : BitVec 5) (rn_unknown : Bool) (k : BitVec 64 → Prog) : Prog :=
  if Rn.toNat = 31 then baseProg Rn k
  else if rn_unknown then .choose 6 (.bits 64) k
  else baseProg Rn k

def exclStoreSingleProg (acqrel : Bool) (dsz : Nat) (rn_unknown rt_unknown : Bool)
    (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 4435 <| .bump 4436 <|
  accExLDSTProg .MemOp_STORE acqrel (Rn.toNat != 31) fun acc =>
  exclBaseProg Rn rn_unknown fun addr =>
  (if rt_unknown then
    Prog.choose 6 (.bits dsz)
   else
    Prog.peek (storeData dsz Rt)) fun d =>
  .call (fun _ => .mem (.exclusivePass addr (dbytes dsz))) fun pass =>
    if pass then
      .call (fun _ => .mem (.write addr (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
      .choose 2887 (.bits 1) fun status =>
        setX Rs (Sail.BitVec.zeroExtend status 64)
          (speExtendedTail (exclArBit acqrel) 1#1 0#1 false)
    else
      speSetDataVATail addr
        (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
          (speExtendedTail (exclArBit acqrel) 1#1 0#1 false))

end
end IsaWitness.Std.LdstKit
