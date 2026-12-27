/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode

/-!
# Shared ScalarFP step helpers for `ModelIface.Decode.FormsStep` (D963)

Provides `Format`, `fpcrAt`/`fpcr_read_run`, `finish`/`finish_run`, `condHolds`/`condition_run`,
and `eodInvalid`/`eodInvalid_run` for `ScalarFP` step proofs.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.ModelIface.Decode.FormsStep.FpKit

inductive Format where
  | half | single | double

@[reducible] def Format.bits : Format → Nat
  | .half => 16
  | .single => 32
  | .double => 64

def Format.select (ftype : BitVec 2) : Option Format :=
  match ftype.toNat with
  | 0 => some .single
  | 1 => some .double
  | 2 => none
  | _ => some .half

theorem Format.legal (f : Format) : SimdReg.Width f.bits := by
  cases f <;> simp [Format.bits, SimdReg.Width]

theorem Format.fits (f : Format) : f.bits ≤ 128 := by
  cases f <;> decide

theorem format_cases (f : BitVec 2) : f = 0#2 ∨ f = 1#2 ∨ f = 2#2 ∨ f = 3#2 := by
  have upper : f.toNat < 4 := f.isLt
  have vals : f.toNat = 0 ∨ f.toNat = 1 ∨ f.toNat = 2 ∨ f.toNat = 3 := by omega
  rcases vals with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))

/-- What a read of FPCR gives. GB10 has no traps for floating-point exceptions, so the six enable bits read as 0. -/
def fpcrAt (r : Regs) : BitVec 64 := r.FPCR &&& ~~~0xFFFFFFFFF800DFF8#64

theorem fpcr_read_run (s : State) : FPCR_read () s = .ok (fpcrAt s.regs) s := by
  change EStateM.Result.ok ((((((s.regs.FPCR &&& ~~~0xFFFFFFFFF80040F8#64) &&& ~~~0x100#64) &&& ~~~0x200#64) &&&
    ~~~0x400#64) &&& ~~~0x800#64) &&& ~~~0x1000#64 &&& ~~~0x8000#64) s = _
  simp only [BitVec.and_assoc, fpcrAt]
  rfl

def finish (fmt : Format) (dst : Fin 32) (seed : BitVec 128) (value : BitVec fmt.bits) : Prog :=
  SimdReg.writeV dst (fun _ => VectorLanes.insert seed 0 fmt.bits value)

theorem finish_run [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (fmt : Format) (dst : Fin 32) (seed : BitVec 128) (value : BitVec fmt.bits)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (finish fmt dst seed value).run s =
      (do let result ← Elem_set seed 0 fmt.bits value; V_set dst.val 128 result : SailM Unit) s :=
        by
  have within : (0 + 1) * fmt.bits ≤ 128 := by
    simpa only [Nat.zero_add, Nat.one_mul] using fmt.fits
  have ins : Elem_set seed (0 : Int) fmt.bits value s =
      .ok (VectorLanes.insert seed 0 fmt.bits value) s :=
    insert_run seed 0 fmt.bits value within s
  rw [finish, ← hVS.writeV_run dst (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _ s ready]
  simp only [Bind.bind, EStateM.bind, ins]

def eodInvalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

theorem eodInvalid_run [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (eodInvalid bti).run s =
      (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    change (BtiStep.bumpsState ks (bumpState k s)).regs = s.regs
    rw [ih]
    rfl

def condHolds (cond : BitVec 4) (p : ProcState) : Bool :=
  let base :=
    match cond.extractLsb' 1 3 with
    | 0#3 => p.Z == 1#1
    | 1#3 => p.C == 1#1
    | 2#3 => p.N == 1#1
    | 3#3 => p.V == 1#1
    | 4#3 => (p.C == 1#1) && (p.Z == 0#1)
    | 5#3 => p.N == p.V
    | 6#3 => (p.N == p.V) && (p.Z == 0#1)
    | _ => true
  if cond.getLsbD 0 && (cond != 0b1111#4) then !base else base

theorem condition_run (cond : BitVec 4) (s : State) :
    ConditionHolds cond s = .ok (condHolds cond s.regs.PSTATE) (bumpState 669 s) := by
  have hcond : cond = BitVec.ofNat 4 cond.toNat := by simp
  have hlt : cond.toNat < 16 := cond.isLt
  have hcases :
      cond.toNat = 0 ∨ cond.toNat = 1 ∨ cond.toNat = 2 ∨ cond.toNat = 3 ∨
      cond.toNat = 4 ∨ cond.toNat = 5 ∨ cond.toNat = 6 ∨ cond.toNat = 7 ∨
      cond.toNat = 8 ∨ cond.toNat = 9 ∨ cond.toNat = 10 ∨ cond.toNat = 11 ∨
      cond.toNat = 12 ∨ cond.toNat = 13 ∨ cond.toNat = 14 ∨ cond.toNat = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  · rw [hcond, h]
    unfold ConditionHolds condHolds
    simp only [bind, EStateM.bind, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.undefined_bool_at, PreSail.chooseAt, pure, EStateM.pure,
      get, getThe, MonadStateOf.get, EStateM.get, bumpState]
    first
    | rfl
    | (rw [show Sail.BitVec.extractLsb (8#4) 3 1 = 4#3 from rfl,
           show BitVec.join1 [BitVec.access (8#4) 0] = 0#1 from rfl]
       cases hc : (s.regs.PSTATE.C == 1#1) <;>
         simp [hc, EStateM.bind, EStateM.pure, PreSail.readReg_apply, Register.PSTATE_get])
    | (rw [show Sail.BitVec.extractLsb (9#4) 3 1 = 4#3 from rfl,
           show BitVec.join1 [BitVec.access (9#4) 0] = 1#1 from rfl]
       cases hc : (s.regs.PSTATE.C == 1#1) <;>
         simp [hc, EStateM.bind, EStateM.pure, PreSail.readReg_apply, Register.PSTATE_get])
    | (rw [show Sail.BitVec.extractLsb (12#4) 3 1 = 6#3 from rfl,
           show BitVec.join1 [BitVec.access (12#4) 0] = 0#1 from rfl]
       cases hv : (s.regs.PSTATE.N == s.regs.PSTATE.V) <;>
         simp [hv, EStateM.bind, EStateM.pure, PreSail.readReg_apply, Register.PSTATE_get])
    | (rw [show Sail.BitVec.extractLsb (13#4) 3 1 = 6#3 from rfl,
           show BitVec.join1 [BitVec.access (13#4) 0] = 1#1 from rfl]
       cases hv : (s.regs.PSTATE.N == s.regs.PSTATE.V) <;>
         simp [hv, EStateM.bind, EStateM.pure, PreSail.readReg_apply, Register.PSTATE_get])

theorem feature_run (f : Feature) (s : State) :
    IsFeatureImplemented f s = .ok (featureAt s.regs f) s := rfl


def fullA64Plan (r : Regs) : Bool × List Nat :=
  if featureAt r .FEAT_SME_FA64 then
    if hostAt r || fullA64El1 r then
      (!(el2At r && !fullA64El2 r) && !(hasEL3 r && !fullA64El3 r), hostSites r ++ el2Sites r)
    else (false, hostSites r)
  else (false, [])

def mergeIfFull (fpcr : BitVec 64) (full : Bool) (r : Regs) : Bool :=
  featureAt r .FEAT_AFP && full && _get_FPCRType_NEP fpcr == 1#1

def mergePlan (fpcr : BitVec 64) (r : Regs) : Bool × List Nat :=
  if streaming r then
    (mergeIfFull fpcr (fullA64Plan r).1 r, (fullA64Plan r).2)
  else (mergeIfFull fpcr true r, [])

def askMerging (fpcr : Regs → BitVec 64) (k : Bool → Prog) : Prog :=
  let select := fun full => testRegs (fun r => mergeIfFull (fpcr r) full r) (k true) (k false)
  testRegs streaming (askFullA64 select) (select true)

theorem testRegs_run (p : Regs → Bool) (t e : Prog) (s : State) :
    (testRegs p t e).run s = if p s.regs then t.run s else e.run s := by
  cases h : p s.regs <;>
    simp [testRegs, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]

theorem askFullA64_run [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    (k : Bool → Prog) (s : State) :
    (askFullA64 k).run s =
      (k (fullA64Plan s.regs).1).run (BtiStep.bumpsState (fullA64Plan s.regs).2 s) := by
  cases hf : featureAt s.regs .FEAT_SME_FA64
  · simp [askFullA64, testRegs_run, fullA64Plan, hf, BtiStep.bumpsState]
  simp only [askFullA64, testRegs_run, hf, ↓reduceIte, hSA.askHost_run]
  have hs (state : State) (rs : List Nat) :
      (List.foldl (fun st site => bumpState site st) state rs).regs = state.regs :=
    bumpsState_regs rs state
  cases hh : hostAt s.regs <;> cases h1 : fullA64El1 s.regs <;>
    cases h2 : el2At s.regs <;> cases h2f : fullA64El2 s.regs <;>
    cases h3 : hasEL3 s.regs <;> cases h3f : fullA64El3 s.regs <;>
    simp [testRegs_run, hs, hh, h1, h2, h2f, h3, h3f, hf, hSA.askEL2_run, fullA64Plan,
      BtiStep.bumpsState, List.foldl_append]

theorem askMerging_run [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    (fpcr : Regs → BitVec 64) (k : Bool → Prog) (s : State) :
    (askMerging fpcr k).run s = (k (mergePlan (fpcr s.regs) s.regs).1).run
      (BtiStep.bumpsState (mergePlan (fpcr s.regs) s.regs).2 s) := by
  unfold askMerging
  cases h : streaming s.regs
  · simp only [testRegs_run, mergePlan, h, Bool.false_eq_true, ↓reduceIte,
      BtiStep.bumpsState, List.foldl_nil]
    cases mergeIfFull (fpcr s.regs) true s.regs <;> rfl
  · simp only [testRegs_run, mergePlan, h, ↓reduceIte, askFullA64_run, bumpsState_regs]
    cases mergeIfFull (fpcr s.regs) (fullA64Plan s.regs).1 s.regs <;> rfl

theorem fullA64Model_run [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    IsFullA64Enabled () s =
      .ok (fullA64Plan s.regs).1 (BtiStep.bumpsState (fullA64Plan s.regs).2 s) := by
  let t := BtiStep.bumpsState (hostSites s.regs) s
  let u := BtiStep.bumpsState (el2Sites s.regs) t
  have th : t.regs = s.regs := bumpsState_regs _ _
  have uh : u.regs = s.regs := (bumpsState_regs _ _).trans th
  have hf : HaveSMEFullA64 () s = .ok (featureAt s.regs .FEAT_SME_FA64) s :=
    feature_run .FEAT_SME_FA64 s
  have hh : IsInHost () s = .ok (hostAt s.regs) t := hSA.isInHost_run s h0 h32 h64
  have he : EL2Enabled () t = .ok (el2At s.regs) u := by
    rw [hSA.el2Query_run t (by rwa [th]) (by rwa [th]), th]
  have h3 : HaveEL EL3 u = .ok (hasEL3 s.regs) u := by
    unfold HaveEL
    have h01 : (EL3 == EL0 || EL3 == EL1) = false := rfl
    have h2 : (EL3 == EL2) = false := rfl
    simp only [h01, h2, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, feature_run,
      pure, EStateM.pure, uh, hasEL3]
    cases hf3 : featureAt s.regs .FEAT_AA64EL3
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [feature_run, uh, h32.2.2]
    · rfl
  have sites : BtiStep.bumpsState (hostSites s.regs ++ el2Sites s.regs) s = u := by
    simp only [BtiStep.bumpsState, List.foldl_append]; rfl
  have tx : t.regs.PSTATE.EL = EL0 := by rwa [th]
  have pa {α : Type} (a : α) (st : State) : (pure a : SailM α) st = .ok a st := rfl
  simp only [IsFullA64Enabled, SailME.run, PreSail.PreSailME.run, bind, EStateM.bind,
    ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, hSA.lift_ok (β := Bool) _ _ _ _ hf,
    hSA.lift_ok (β := Bool) _ _ _ _ hh, hSA.lift_ok (β := Bool) _ _ _ _ he,
    hSA.lift_ok (β := Bool) _ _ _ _ h3, hSA.lift_read (β := Bool), pure, ExceptT.pure,
    EStateM.pure]
  cases hva : featureAt s.regs .FEAT_SME_FA64 <;> cases host : hostAt s.regs <;>
    cases c1 : fullA64El1 s.regs <;> cases h2 : el2At s.regs <;> cases c2 : fullA64El2 s.regs <;>
    cases hl3 : hasEL3 s.regs <;> cases c3 : fullA64El3 s.regs <;>
    simp [fullA64El1] at c1 <;> simp [fullA64El2] at c2 <;> simp [fullA64El3] at c3 <;>
    simp [fullA64Plan, hva, host, h2, hl3, fullA64El1, fullA64El2, fullA64El3, c1, c2, c3,
      h0, tx, th, uh, EStateM.pure, EStateM.bind, ExceptT.bindCont, pure, pa,
      hSA.lift_ok (β := Bool) _ _ _ _ hh, hSA.lift_ok (β := Bool) _ _ _ _ he,
      hSA.lift_ok (β := Bool) _ _ _ _ h3, hSA.lift_read (β := Bool),
      SailME.throw, PreSail.PreSailME.throw, List.foldl_append, BtiStep.bumpsState, sites] <;>
    (try rfl)

theorem merging_run [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    (fpcr : BitVec 64) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    IsMerging fpcr s = .ok (mergePlan fpcr s.regs).1
      (BtiStep.bumpsState (mergePlan fpcr s.regs).2 s) := by
  have fp (t : State) := feature_run .FEAT_AFP t
  have sme (t : State) := feature_run .FEAT_SME t
  let t := BtiStep.bumpsState (fullA64Plan s.regs).2 s
  have hr : t.regs = s.regs := bumpsState_regs _ _
  have a32 : UsingAArch32 () s = .ok false s :=
    hEod.usingAArch32_run s cfg.aarch64 cfg.aa64el0
  have a32t : UsingAArch32 () t = .ok false t :=
    hEod.usingAArch32_run t (by simpa only [hr] using cfg.aarch64)
      (by simpa only [hr] using cfg.aa64el0)
  have full : IsFullA64Enabled () s = .ok (fullA64Plan s.regs).1 t :=
    fullA64Model_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  cases hs : featureAt s.regs .FEAT_SME <;> cases hm : s.regs.PSTATE.SM == 1#1 <;>
    cases ha : featureAt s.regs .FEAT_AFP <;> cases hf : (fullA64Plan s.regs).1 <;>
    simp [IsMerging, HaveSME, HaveAltFP, streaming, mergePlan, mergeIfFull, hs, hm, ha, hf,
      full, fp, sme, hr, a32, a32t, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
      BtiStep.bumpsState] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.FpKit
