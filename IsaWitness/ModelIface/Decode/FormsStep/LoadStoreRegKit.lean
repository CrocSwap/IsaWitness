/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

def widthOf : ExtendType → Nat
  | .ExtendType_UXTB | .ExtendType_SXTB => 8
  | .ExtendType_UXTH | .ExtendType_SXTH => 16
  | .ExtendType_UXTW | .ExtendType_SXTW => 32
  | .ExtendType_UXTX | .ExtendType_SXTX => 64

def unsigned : ExtendType → Bool
  | .ExtendType_UXTB | .ExtendType_UXTH | .ExtendType_UXTW | .ExtendType_UXTX => true
  | _ => false

def kind (bits : BitVec 3) : ExtendType :=
  match bits with
  | 0#3 => .ExtendType_UXTB
  | 1#3 => .ExtendType_UXTH
  | 2#3 => .ExtendType_UXTW
  | 3#3 => .ExtendType_UXTX
  | 4#3 => .ExtendType_SXTB
  | 5#3 => .ExtendType_SXTH
  | 6#3 => .ExtendType_SXTW
  | _ => .ExtendType_SXTX

def hiIndex (w : Nat) (ext : ExtendType) (amount : Nat) : Int :=
  min (widthOf ext : Int) ((w : Int) - (amount : Int)) - 1

def seed {w : Nat} (ext : ExtendType) (amount : Nat) (v : BitVec w) :
    BitVec ((Sail.Int.toNatChecked (hiIndex w ext amount) - 0 + 1) +
      Sail.Int.toNatChecked (amount : Int)) :=
  Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (hiIndex w ext amount)) 0 +++
    Zeros (n := Sail.Int.toNatChecked (amount : Int))

def regValue {w : Nat} (ext : ExtendType) (amount : Nat) (v : BitVec w) : BitVec w :=
  if unsigned ext then Sail.BitVec.zeroExtend (seed ext amount v) w
  else sign_extend (seed ext amount v) w

def extendSites : List Nat := [2457, 2458]

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

private theorem hi_nonnegative (w : Nat) (ext : ExtendType) (amount : Nat)
    (hw : 8 ≤ w) (ha : amount ≤ 4) : 0 ≤ hiIndex w ext amount := by
  have hpos : 8 ≤ widthOf ext := by cases ext <;> decide
  simp only [hiIndex, Int.min_def]
  split <;> omega

private theorem seed_width (w : Nat) (ext : ExtendType) (amount : Nat)
    (hw : 8 ≤ w) (ha : amount ≤ 4) :
    (Sail.Int.toNatChecked (hiIndex w ext amount) - 0 + 1) +
      Sail.Int.toNatChecked (amount : Int) ≤ w := by
  have h := hi_nonnegative w ext amount hw ha
  rw [Sail.Int.toNatChecked, ite_eq_left h]
  have ham : Sail.Int.toNatChecked (amount : Int) = amount := by
    rw [Sail.Int.toNatChecked, ite_eq_left (Int.natCast_nonneg amount), Int.toNat_natCast]
  rw [ham]
  have upper : hiIndex w ext amount ≤ (w : Int) - amount - 1 := by
    simp only [hiIndex, Int.min_def]
    split <;> omega
  omega

private theorem extend_run {w n : Nat} (v : BitVec n) (u : Bool) (s : State)
    (hne : 0 < n) (hle : n ≤ w) :
    Extend v w u s = .ok (if u then Sail.BitVec.zeroExtend v w else sign_extend v w) s := by
  have hn0 : (n ≥b 0) = true := decide_eq_true (by omega)
  have hn1 : (n >b 0) = true := decide_eq_true (by omega)
  have hn2 : (w ≥b n) = true := decide_eq_true (by omega)
  cases u <;> simp only [Extend, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
    Sail.BitVec.length, hn0, hn1, hn2, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
    pure, EStateM.pure, castSame]

theorem extendReg_run (w : Nat) (ext : ExtendType) (amount : Nat) (rm : BitVec 5) (v : BitVec w)
    (s : State) (hw : 8 ≤ w) (ha : amount ≤ 4) (read : X_read rm.toNat w s = .ok v s) :
    ExtendReg rm.toNat ext amount w s =
      .ok (regValue ext amount v) (BtiStep.bumpsState extendSites s) := by
  have lo : ((amount : Int) ≥b 0) = true := decide_eq_true (by omega)
  have hi : ((amount : Int) ≤b 4) = true := decide_eq_true (by omega)
  have hlen := hi_nonnegative w ext amount hw ha
  have hseed := seed_width w ext amount hw ha
  have hne : 0 < (Sail.Int.toNatChecked (hiIndex w ext amount) - 0 + 1) +
      Sail.Int.toNatChecked (amount : Int) := by omega
  have bound : (0 ≤b hiIndex w ext amount) = true := decide_eq_true hlen
  have model := extend_run (seed ext amount v) (unsigned ext)
    (BtiStep.bumpsState extendSites s) hne hseed
  cases ext <;>
    simp only [ExtendReg, lo, hi, Bool.true_and, Bool.or_false, Bool.not_true,
      ArmFull.assert, PreSail.assert, bind, EStateM.bind, Functor.map, EStateM.map, castSame,
      read, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      PreSail.undefined_bool_at, PreSail.undefined_int_at, PreSail.chooseAt, pure, EStateM.pure,
      get, getThe, MonadStateOf.get, EStateM.get, unsigned, widthOf, hiIndex, seed, extendSites,
      BtiStep.bumpsState, List.foldl, bumpState] at bound model ⊢ <;>
    simp only [ite_true, EStateM.pure] <;>
    erw [read] <;>
    erw [bound] <;>
    simp only [ite_true, ↓reduceIte, EStateM.pure, regValue, unsigned, Bool.false_eq_true] <;>
    erw [model] <;> rfl

def regLoadProg (dsz regsize : Nat) (signed : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType)
    (sh : Nat) : Prog :=
  .peek (rd64 Rm) fun v =>
    bumps extendSites (loadProg 4546 4547 dsz regsize signed Rn Rt (regValue ext sh v)
      false false false true)

def regStoreProg (dsz : Nat) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) : Prog :=
  .peek (rd64 Rm) fun v =>
    bumps extendSites (storeProg 4546 4547 dsz Rn Rt (regValue ext sh v)
      false false false false true)

def regDecode (ok b : Bool) (ks : List Nat) (k : Prog) : Prog :=
  if ok then bumps ks (EodCases.eodW b k) else EodCases.eodW b undefProg

def regUndefM : SailM Unit := do
  (__ArmCertEndOfDecode ())
  (sailThrow ((.Error_Undefined ())) : SailM Unit)

def regOkM (m : SailM Unit) : SailM Unit := do
  (__ArmCertEndOfDecode ())
  m

private def regMsgS : String := "sail-inputs/15-instrs64.sail:35245.72-35245.73"
private def regMsgZ : String := "sail-inputs/15-instrs64.sail:35248.73-35248.74"

private theorem reg_eq (datasize : Nat) (extend_type : ExtendType) (m : Nat) (memop : MemOp)
    (n : Nat) (nontemporal : Bool) (postindex : Bool) (regsize : Nat) (rt_unknown : Bool)
    (shift : Nat) (is_signed : Bool) (t : Nat) (tagchecked wb_unknown wback : Bool) :
    execute_aarch64_instrs_memory_single_general_register datasize extend_type m memop n
      nontemporal postindex regsize rt_unknown shift is_signed t tagchecked wb_unknown wback =
    (ExtendReg m extend_type shift 64 >>= fun offset =>
      ldstBody 4546 4547 regMsgS regMsgZ datasize memop n nontemporal offset postindex regsize
        rt_unknown is_signed t tagchecked wb_unknown wback) := rfl

private theorem xm_read (Rm : BitVec 5) (s : State) :
    X_read (Rm.toNat : Int) 64 s = .ok (rd64 Rm s.regs) s := by
  rw [x_read64_total_spec _ _ Rm.isLt]
  rfl

theorem regLoad_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
    (hfit : dsz ≤ regsize) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) (hsh : sh ≤ 4)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_register dsz ext Rm.toNat .MemOp_LOAD Rn.toNat
      false false regsize false sh signed Rt.toNat true false false s =
      (regLoadProg dsz regsize signed Rn Rt Rm ext sh).run s := by
  rw [reg_eq, regLoadProg, run_peek, run_bumps]
  refine (bind_okS (extendReg_run 64 ext sh Rm (rd64 Rm s.regs) s (by omega) hsh
    (xm_read Rm s))).trans ?_
  exact loadB_run _ _ _ _ dsz regsize signed hd hr hfit Rn Rt _ false false false true _
    (memReady_regs (bumpsState_regs _ _) hm)

theorem regStore_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat)
    (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) (hsh : sh ≤ 4)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_register dsz ext Rm.toNat .MemOp_STORE Rn.toNat
      false false regsize false sh false Rt.toNat true false false s =
      (regStoreProg dsz Rn Rt Rm ext sh).run s := by
  rw [reg_eq, regStoreProg, run_peek, run_bumps]
  refine (bind_okS (extendReg_run 64 ext sh Rm (rd64 Rm s.regs) s (by omega) hsh
    (xm_read Rm s))).trans ?_
  exact storeB_run _ _ _ _ dsz hd regsize Rn Rt _ false false false false true _
    (memReady_regs (bumpsState_regs _ _) hm)

theorem regDecode_run (ok b : Bool) (ks : List Nat) (k : Prog) (m : SailM Unit) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = b) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hm : ∀ u : State, u.regs = s.regs → m u = k.run u) :
    (if ok then regOkM m (bumpsState ks s) else regUndefM s) = (regDecode ok b ks k).run s := by
  have hr := bumpsState_regs ks s
  cases ok
  · simp only [regDecode, Bool.false_eq_true, ↓reduceIte]
    exact eod_bind b _ undefProg s hb nrw aa64 rfl
  · simp only [regDecode, ↓reduceIte, run_bumps]
    exact eod_bind b m k _ (by rw [hr]; exact hb) (by rw [hr]; exact nrw)
      (by rw [hr]; exact aa64) (hm _ hr)

theorem bit3_cases (b : BitVec 3) :
    b = 0#3 ∨ b = 1#3 ∨ b = 2#3 ∨ b = 3#3 ∨ b = 4#3 ∨ b = 5#3 ∨ b = 6#3 ∨ b = 7#3 := by
  revert b; decide

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit
