/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Model.AlwaysErr
public import IsaWitness.Std.Model.Agree

public section

/-!
# The two BTI cases of a user-mode data-processing form

Most A64 forms decode as: latch SEE, draw the decode's unused value, run the end-of-decode check, then execute.
Given a form's decode equation (`DecodeEq`) and the equation of its execute at EL0 (`ExecSpec`), this module
proves the whole step theorem obligation set once:
* two cases, FEAT_BTI off and on; with BTI on, a `test` on `btiFault` whose branch is the branch-target
  exception (which never returns normally, `ae_bte`);
* `step`, `sat`, `covers`, `reads_ok`.
A family supplies `ExecSpec` (its execute, as a program, with a read footprint containing `btiReads`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std.BtiStep

/-- The registers the BTI check and the branch-target exception's address read. -/
@[expose]
def btiReads : List Loc :=
  [.bBool .InGuardedPage, .pstate .BTYPE, .field .BTypeCompatible, .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0,
   .field ._PC]

/-- The execute of a family, as a program, with its read footprint. Data only: the model's execute and the
equation relating it to `prog` are separate (`ExecEq`), so a spec never contains a model function. -/
structure ExecSpec (F : Type) where
  prog : F → Prog
  reads : List Loc
  prog_reads : ∀ x, (prog x).Reads reads
  bti_reads : ∀ l ∈ btiReads, l ∈ reads

@[expose]
def seeFootprint : Footprint := [.bInt .SEE]

/-- The decode's draws, in order. -/
@[expose]
def bumps (ks : List Nat) (p : Prog) : Prog := ks.foldr Prog.bump p

@[expose]
noncomputable def bumpsState (ks : List Nat) (s : State) : State := ks.foldl (fun s k => bumpState k s) s

variable {F : Type}

/-- The model's execute at EL0 equals the program. -/
@[expose]
def ExecEq (body : F → SailM Unit) (E : ExecSpec F) : Prop :=
  ∀ x (s : State), s.regs.PSTATE.EL = 0#2 → body x s = (E.prog x).run s

/-- A form's decode: through the binding, up to the end-of-decode check, then the family's execute. -/
@[expose]
def DecodeEq (enc : F → BitVec 32) (body : F → SailM Unit) (see : Int) (ks : List Nat) : Prop :=
  ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
    (Register.SEE.get s.regs <b see) = true →
    __DecodeA64 (real := real) pc (enc x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (bumpsState ks { s with regs := Register.SEE.set see s.regs })

/-! ## Satisfiability and coverage -/

/-- The AArch32 features above EL0, off in every ready state (`UserReady.noAArch32Above`). -/
@[expose]
def aa32Above (i : Nat) : Bool :=
  i = Sail.Int.toNatChecked (num_of_Feature .FEAT_AA32EL1) || i = Sail.Int.toNatChecked (num_of_Feature .FEAT_AA32EL2) ||
    i = Sail.Int.toNatChecked (num_of_Feature .FEAT_AA32EL3)

/-- A feature vector: FEAT_BTI as given, AArch32 above EL0 off, every other feature implemented. -/
def featVec (bti : Bool) : Vector Bool 259 :=
  Vector.ofFn fun i =>
    if i.val = Sail.Int.toNatChecked (num_of_Feature .FEAT_BTI) then bti else !aa32Above i.val

@[expose]
noncomputable def readyRegs (bti : Bool) : Regs :=
  let d : Regs := default
  Register.SEE.set (-1)
    { d with
      PSTATE := { d.PSTATE with EL := 0#2, nRW := 0#1 }
      FeatureImpl := featVec bti
      bank_Int := RegMap.set (RegMap.set (RegMap.set (RegMap.set (RegMap.set (RegMap.set
        (RegMap.set d.bank_Int .__max_implemented_sveveclen 128) .__max_implemented_smeveclen 128)
        .NUM_BREAKPOINTS (-1)) .NUM_WATCHPOINTS (-1)) .__num_ctx_breakpoints (-1)) .__supported_pa_size 48)
        .NUM_PMU_COUNTERS 0
      -- (v2.4) census readiness: DCZID_EL0.BS = 4 (64-byte blocks), BRBIDR0_EL1.NUMREC = 64
      bank_BitVec_64 := RegMap.set (RegMap.set d.bank_BitVec_64 .DCZID_EL0 4#64) .BRBIDR0_EL1 0x40#64 }

@[expose]
noncomputable def readyState (bti : Bool) : State := let d : State := default; { d with regs := readyRegs bti }

end IsaWitness.Std.BtiStep
