/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt

@[expose] public section

/-! [F] (D1009) Decode-retry and `SEE`-frame facts for `s3_partSeeRetryV2_proved`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.SeeRetryDecode

/-- 32-bit encoding of `MSR (immediate)` with `op1 = 0`, given `CRm` and `op2`. -/
def msrImmWord (crm : BitVec 4) (op2 : BitVec 3) : BitVec 32 :=
  0xD500401F#32 ||| (crm.zeroExtend 32 <<< 8) ||| (op2.zeroExtend 32 <<< 5)

class Facts : Prop where
  armC_autia_decode : ∀ {real : Type} [Sail.SailReal real] (t : State),
    (__DecodeA64 (real := real) t.regs._PC.toNat 0xD50321BF#32 : SailM Unit)
      { t with regs := Register.SEE.set 63 t.regs } =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
      (BtiStep.bumpsState [4018] { t with regs := Register.SEE.set 104 t.regs })
  armC_autib_decode : ∀ {real : Type} [Sail.SailReal real] (t : State),
    (__DecodeA64 (real := real) t.regs._PC.toNat 0xD50321FF#32 : SailM Unit)
      { t with regs := Register.SEE.set 65 t.regs } =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
      (BtiStep.bumpsState [4018] { t with regs := Register.SEE.set 104 t.regs })
  retry_msr_unalloc : ∀ {real : Type} [Sail.SailReal real] (pc : Int) (t : State)
    (op2 : BitVec 3) (crm : BitVec 4),
    (op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3) → ¬ (op2 = 1#3 ∧ crm = 0#4) →
    Register.SEE.get t.regs = 703 →
    (__DecodeA64 (real := real) pc (msrImmWord crm op2) : SailM Unit) t =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) t
  memPremises_seeSet : ∀ (s : State) (k : Int) (ks : List Nat),
    s.regs.PSTATE.EL = 0#2 → IsaWitness.Std.Regime.noAArch32Above s.regs →
    SecurityEncodingValid s.regs → Mem.Store.MemPremises s →
    Mem.Store.MemPremises (BtiStep.bumpsState ks { s with regs := Register.SEE.set k s.regs })

end IsaWitness.ModelIface.Step.SeeRetryDecode
