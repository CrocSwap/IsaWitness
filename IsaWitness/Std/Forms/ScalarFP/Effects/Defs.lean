/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Exception

public section

/-! Typed intermediate results for scalar FP programs, lowered to the ordinary effect language. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

inductive ControlQuery where
  | aarch32
  | streaming
  | fullA64

namespace ControlQuery

@[expose] noncomputable def model : ControlQuery → SailM Bool
  | .aarch32 => UsingAArch32 ()
  | .streaming => InStreamingMode ()
  | .fullA64 => IsFullA64Enabled ()

def plan : ControlQuery → Regs → Bool × List Nat
  | .aarch32, _ => (false, [])
  | .streaming, r => (SimdAccess.streaming r, [])
  | .fullA64, r => fullA64Plan r

end ControlQuery

@[expose] def setUfc (r : Regs) : Regs :=
  { r with FPSR := Sail.BitVec.updateSubrange r.FPSR 3 3 1#1 }

@[expose] noncomputable def ufcModel : SailM Unit := do
  let r ← readReg Register.FPSR
  writeReg Register.FPSR (Sail.BitVec.updateSubrange r 3 3 1#1)

@[expose] noncomputable def tinyRoundModel (fpexc : Bool) : SailM Unit := do
  let a32 ← UsingAArch32 ()
  if a32 then
    let fpscr ← FPSCR_read__1 ()
    FPSCR_write (_update_FPSCR_Type_UFC fpscr 1#1)
  else if fpexc then ufcModel else pure ()

/-- Value-relevant sites in the frozen scalar arithmetic programs. -/
@[expose] def arithmeticChoiceSites : List Nat :=
  [891, 892, 893, 894, 895, 896, 897, 900, 901, 902, 903,
   904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914,
   915, 916, 917, 919, 920, 921, 922, 923, 924, 925, 926,
   927, 928, 929, 930, 931, 932, 933, 934, 973, 974, 975,
   976, 977, 978, 979, 980, 981, 982, 983, 984, 1013, 1014,
   1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025,
   1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036,
   1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1128,
   1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139,
   1140, 1141]

inductive Effects (α : Type) : Type 1 where
  | pure (value : α)
  | alternate (next : Bool → Effects α)
  | query (control : ControlQuery) (next : Bool → Effects α)
  | ufc (next : Effects α)
  | tinyRound (fpexc : Bool) (next : Effects α)
  | bump (site : Nat) (next : Effects α)
  | choose {β : Type} (site : Nat) (generator : Undef β) (pureDraw : generator.Pure)
      (recorded : site ∈ arithmeticChoiceSites)
      (next : β → Effects α)
  | fpException (except : FPExc) (fpcr : BitVec 64) (next : Effects α)
  | raise (error : exception)

namespace Effects

@[expose] def bind {α β : Type} (m : Effects α) (k : α → Effects β) : Effects β :=
  match m with
  | .pure a => k a
  | .alternate next => .alternate (fun a => bind (next a) k)
  | .query control next => .query control (fun a => bind (next a) k)
  | .ufc next => .ufc (bind next k)
  | .tinyRound fpexc next => .tinyRound fpexc (bind next k)
  | .bump site next => .bump site (bind next k)
  | .choose site generator h recorded next => .choose site generator h recorded (fun a => bind (next a) k)
  | .fpException except fpcr next => .fpException except fpcr (bind next k)
  | .raise e => .raise e

instance : Monad Effects where
  pure := .pure
  bind := bind

@[expose] def alternateFP : Effects Bool := .alternate .pure

@[expose] def ask (control : ControlQuery) : Effects Bool := .query control .pure

@[expose] def markUnderflow : Effects Unit := .ufc (.pure ())

@[expose] def markTinyRound (fpexc : Bool) : Effects Unit := .tinyRound fpexc (.pure ())

@[expose] def sample {α : Type} (site : Nat) (generator : Undef α) (pureDraw : generator.Pure)
    (recorded : site ∈ arithmeticChoiceSites := by decide) : Effects α :=
  .choose site generator pureDraw recorded .pure

@[expose] def signal (except : FPExc) (fpcr : BitVec 64) : Effects Unit :=
  .fpException except fpcr (.pure ())

@[expose] noncomputable def alternateModel : SailM Bool := do
  if (← HaveAltFP ()) then return !(← UsingAArch32 ()) else return false

@[expose] noncomputable def sail {α : Type} (m : Effects α) : SailM α :=
  match m with
  | .pure a => EStateM.pure a
  | .alternate next => do
    let a ← alternateModel
    sail (next a)
  | .query control next => do
    let a ← control.model
    sail (next a)
  | .ufc next => do
    ufcModel
    sail next
  | .tinyRound fpexc next => do
    tinyRoundModel fpexc
    sail next
  | .bump site next => do
    let _ ← occLabel site
    sail next
  | .choose site generator _ _ next => do
    let label ← occLabel site
    let a ← generator.run label
    sail (next a)
  | .fpException except fpcr next => do
    FPProcessException except fpcr
    sail next
  | .raise e => sailThrow e

end Effects
end IsaWitness.Std.Forms.ScalarFP
