/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects

@[expose] public noncomputable section

/-! # LOAD/STORE kit: pointer-authenticated loads (LDRAA, LDRAB; FEAT_PAuth)

`execute_aarch64_instrs_memory_single_general_immediate_signed_pac`: the address draw (site 4580,
unused), the
access descriptor, the execute's own writeback-overlap choice (`Unpredictable_WBOVERLAPLD`, site
1208, when
`wback ∧ n = t ∧ n ≠ 31`), the base (`SP` or `X[n]`), the data-address authentication
`AuthDA`/`AuthDB` with
modifier `X[31] = 0` (the typed `.pac` call), the SP alignment check (after the authentication), the
8-byte read,
`X[t]`, then the writeback of the authenticated address plus offset.

* `authDA_readCfg` / `authDB_readCfg`: a successful authentication keeps `readCfg`.
* `ldraProg` / `ldra_run`: the execute as a program. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
    IsaWitness.Std.BtiStep
open IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

/-- The data-address authentication with the selected key, modifier zero. -/
def ldraAuth (keyA : Bool) (a : BitVec 64) : Call (BitVec 64) :=
  .pac (.auth (if keyA then .da else .db) a 0#64 true)

/-- The base register, read without the alignment check (LDRA checks after authenticating). -/
def ldraBase (Rn : BitVec 5) (k : BitVec 64 → Prog) : Prog :=
  if Rn.toNat = 31 then .peek (fun r => r.SP_EL0) k else .peek (rd64 Rn) k

/-- The SP alignment check when the base is SP. -/
def spCheckIf (Rn : BitVec 5) (k : Prog) : Prog :=
  if Rn.toNat = 31 then spCheckProg k else k

/-- From the base on: authenticate, check SP alignment, read 8 bytes, write `X[t]`, write back. -/
def ldraTail (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb wbU : Bool) (acc : AccessDescriptor) :
    Prog :=
  ldraBase Rn fun b =>
  .call (fun _ => ldraAuth keyA b) fun a =>
  spCheckIf Rn <|
  .call (fun _ => .mem (.read (a + offset) 8 acc)) fun d =>
  setX Rt d (wbTail Rn wb wbU (a + offset))

/-- The execute's writeback-overlap choice (no end of decode around it); `k wback wb_unknown`. -/
def ldraOverlap (overlap wb0 : Bool) (k : Bool → Bool → Prog) : Prog :=
  if overlap then
    .choose 1208 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => nopProg
      | 1 => undefProg
      | 2 => k true true
      | _ => k false false
  else k wb0 false

def ldraProg (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb0 tc : Bool) : Prog :=
  .bump 4580 <|
  accGPRProg .MemOp_LOAD false false tc fun acc =>
  ldraOverlap (wb0 && Rn.toNat == Rt.toNat && Rn.toNat != 31) wb0 fun wb wbU =>
  ldraTail Rn Rt offset keyA wb wbU acc

/-! ## Effects, over the LDRA lists (the load lists plus the authentication call) -/

def ldraCalls : List CallKind := ldstCalls ++ [.pac]

/-- The list-valued effect facts of a program under the LDRA lists. -/
structure FxA (p : Prog) : Prop where
  w : p.Writes ldstWrites
  c : p.Calls ldraCalls
  k : p.ChoiceSites ldstChoices

/-- The model's writeback (when `wb`; UNKNOWN when `wbU`), then the SPE tail. -/
noncomputable def ldraWb (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) : SailM Unit :=
  if wb = true then
    (((if wbU = true then __UNKNOWN_bits 64 else pure a) >>= fun address =>
        if (Rn.toNat == 31) = true then SP_set address else
            X_set (↑Rn.toNat) 64 address) >>= fun _ =>
      readReg Register.SPESampleInFlight >>= fun w__8 =>
        if w__8 = true then SPESampleGeneralPurposeLoadStore () else pure ())
  else
    (readReg Register.SPESampleInFlight >>= fun w__8 =>
      if w__8 = true then SPESampleGeneralPurposeLoadStore () else pure ())

/-- The model after the base, the authentication and the alignment check: the read, `X[t]`, the
  writeback. -/
noncomputable def ldraModelTail (Rn Rt : BitVec 5) (offset : BitVec 64) (wb wbU : Bool) (acc :
    AccessDescriptor)
    (address : BitVec 64) : SailM Unit := do
  let data ← Mem_read (address + offset) 8 acc
  X_set (↑Rt.toNat) 64 data
  ldraWb Rn wb wbU (address + offset)

namespace EodEffectsA

variable {F : Type}

/-- `EodEffects.effects` over the LDRA lists. -/
noncomputable def effects {f : Form} (D : Bool → F → Prog) (ks : List Nat) (ls : List Loc)
    (hD : ∀ b x, (D b x).Reads ls) (enc : F → BitVec 32) {em ei eo hidx hfl}
    (hfx : ∀ b x, FxA (D b x)) :
    FormEffects (EodCases.spec (f := f) D ks ls hD enc em ei eo hidx hfl) where
  writes := .bInt .SEE :: ldstWrites
  writes_ok := by
    intro c hc real _ x
    have hx := fun b =>
        BtiStep.writes_mono (fun l hl => List.mem_cons_of_mem (Loc.bInt .SEE) hl) (hfx b x).w
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.see_in _) (BtiStep.bumps_writes ks (hx false))
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.see_in _) (BtiStep.bumps_writes ks (hx true))
    cases hc
  calls := ldraCalls
  calls_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_calls ks (hfx false x).c)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_calls ks (hfx true x).c)
    cases hc
  choices := ldstChoices
  choices_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_choices ks (hfx false x).k)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_choices ks (hfx true x).k)
    cases hc
  raises := true
  raises_ok := fun h => by cases h
  raiseKinds_ok := by intros; exact Prog.raises_all _
  invisible_sub := by simp

end EodEffectsA

end IsaWitness.Std.LdstKit
