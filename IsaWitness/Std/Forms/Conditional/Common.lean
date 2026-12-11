/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Conditional.Common.Defs
import all IsaWitness.Std.Forms.Conditional.Common.Defs
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Conditional

-- CORE: normalized truth table of the architectural NZCV predicate, including condition 1111.
theorem condition_run (cond : BitVec 4) (s : State) :
    ConditionHolds cond s = .ok (holds cond s.regs.PSTATE) (bumpState 669 s) := by
  have groupEq : BitVec.setWidth 3 (Sail.BitVec.extractLsb cond 3 1) = cond.extractLsb' 1 3 := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  have inversion := IsaWitness.Std.Decode.singletonAccess cond 0 (by decide)
  unfold ConditionHolds holds
  rw [groupEq, inversion]
  generalize cond.extractLsb' 1 3 = group
  rcases group with ⟨n, hn⟩
  change n < 8 at hn
  have asLiteral {k : Nat} (bound : k < 8) :
      (⟨⟨k, bound⟩⟩ : BitVec 3) = BitVec.ofNat 3 k := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt bound]
  iterate 8
    rcases n with _ | n
    · have hn' := asLiteral hn
      simp only [hn', bind, EStateM.bind, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.undefined_bool_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe,
        MonadStateOf.get, EStateM.get, PreSail.readReg_apply, Register.PSTATE_get, bumpState]
      cases cond.getLsbD 0 <;> simp only [BitVec.ofBool, BitVec.reduceBEq, Bool.false_and, Bool.true_and]
      all_goals
        first
        | rfl
        | cases hc : (s.regs.PSTATE.C == 1#1) <;> cases hv : (s.regs.PSTATE.N == s.regs.PSTATE.V) <;>
          simp only [hc, hv, Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte, EStateM.bind,
            EStateM.pure, PreSail.readReg_apply, Register.PSTATE_get] <;> rfl
  omega

theorem readsList_bti : ∀ l ∈ BtiStep.btiReads, l ∈ readsList :=
  fun l h => List.mem_append_right _ (AddSubShift.readsList_bti l h)

theorem gprReads {r r' : Regs} (h : Agree readsList r r') : Agree AddSubShift.readsList r r' :=
  fun l hl => h l (List.mem_append_right _ hl)

theorem holds_agree {r r' : Regs} (h : Agree readsList r r') (cond : BitVec 4) :
    holds cond r.PSTATE = holds cond r'.PSTATE := by
  have he := congrArg (fun x : Regs => x.PSTATE) (h .nzcv (by simp [readsList]))
  change { r'.PSTATE with N := r.PSTATE.N, Z := r.PSTATE.Z, C := r.PSTATE.C, V := r.PSTATE.V } =
      r'.PSTATE at he
  have hN := congrArg ProcState.N he
  have hZ := congrArg ProcState.Z he
  have hC := congrArg ProcState.C he
  have hV := congrArg ProcState.V he
  change r.PSTATE.N = r'.PSTATE.N at hN
  change r.PSTATE.Z = r'.PSTATE.Z at hZ
  change r.PSTATE.C = r'.PSTATE.C at hC
  change r.PSTATE.V = r'.PSTATE.V at hV
  simp only [holds, hN, hZ, hC, hV]

theorem sample_frames (taken : Bool) : sampleFootprint.Frames (recordSample taken) := by
  intro r
  simp [sampleFootprint, Footprint.restore, Loc.copy, recordSample, Register.SPESampleOpType_set,
    Register.SPESampleEvents, Register.SPESampleClass, Register.SPESampleSubclass, Regs.ref_BitVec_64,
    Regs.ref_BitVec_2, Regs.ref_BitVec_8, regmap_set_self]

theorem record_run (taken : Bool) (s : State) :
    SPESampleAddOpOther true taken s = .ok () { s with regs := recordSample taken s.regs } := by
  simp only [SPESampleAddOpOther, SPESampleAddOpOther__1, recordSample, eventBits, subclassBits,
    Bool.true_and, bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply]
  rfl

theorem inFlight_agree {r r' : Regs} (h : Agree readsList r r') :
    Register.SPESampleInFlight.get r = Register.SPESampleInFlight.get r' := by
  have he := congrArg Register.SPESampleInFlight.get (h (.bBool .SPESampleInFlight) (by simp [readsList]))
  simpa [Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool] using he

theorem sample_agree (taken : Bool) {r r' : Regs} (h : Agree readsList r r') :
    Agree sampleFootprint (recordSample taken r) (recordSample taken r') := by
  have he := congrArg Register.SPESampleEvents.get (h (.bBitVec_64 .SPESampleEvents) (by simp [readsList]))
  have hs := congrArg Register.SPESampleSubclass.get (h (.bBitVec_8 .SPESampleSubclass) (by simp [readsList]))
  have events : Register.SPESampleEvents.get r = Register.SPESampleEvents.get r' := by
    simpa [Loc.copy, Register.SPESampleEvents, Regs.ref_BitVec_64] using he
  have subclass : Register.SPESampleSubclass.get r = Register.SPESampleSubclass.get r' := by
    simpa [Loc.copy, Register.SPESampleSubclass, Regs.ref_BitVec_8] using hs
  intro l hl
  change r.bank_BitVec_64 .SPESampleEvents = r'.bank_BitVec_64 .SPESampleEvents at events
  change r.bank_BitVec_8 .SPESampleSubclass = r'.bank_BitVec_8 .SPESampleSubclass at subclass
  simp only [sampleFootprint, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;>
    simp [recordSample, events, subclass, Loc.copy, Register.SPESampleOpType_set,
      Register.SPESampleEvents, Register.SPESampleClass, Register.SPESampleSubclass,
      Regs.ref_BitVec_64, Regs.ref_BitVec_2, Regs.ref_BitVec_8]

def sampleProg (taken : Bool) : Prog :=
  .test (fun s => Register.SPESampleInFlight.get s.regs)
    (.setRegs (fun _ => recordSample taken) sampleFootprint (fun _ => sample_frames taken) .done) .done

theorem sample_reads (taken : Bool) : (sampleProg taken).Reads readsList :=
  .test (fun _ _ h => inFlight_agree h) (.setRegs (fun _ _ _ _ _ h => sample_agree taken h) .done) .done

end IsaWitness.Std.Forms.Conditional
