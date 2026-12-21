/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace IsaWitness.Std.SysTable.Ssbs
private theorem discardUnit (m : SailM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s
  cases h : m s with
  | ok u t => cases u; simp [Bind.bind, EStateM.bind, h, pure, EStateM.pure]
  | error e t => simp [Bind.bind, EStateM.bind, h]

theorem ssbs_read (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegRead el 3#2 3#3 4#4 6#3 2#4 t =
      SSBS_SysRegRead_2e7b32f98c2852d5 el 3#2 3#3 4#4 6#3 2#4 t := by
  simp only [AArch64_AutoGen_SysRegRead,
    AArch64_AutoGen_SysRegRead__seg0,
    AArch64_AutoGen_SysRegRead__seg1,
    AArch64_AutoGen_SysRegRead__seg2,
    AArch64_AutoGen_SysRegRead__seg3,
    AArch64_AutoGen_SysRegRead__seg4,
    AArch64_AutoGen_SysRegRead__seg5,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, discardUnit]

theorem ssbs_write (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 4#4 6#3 2#4 t =
      SSBS_SysRegWrite_9913e9eaee3498e8 el 3#2 3#3 4#4 6#3 2#4 t := by
  simp only [AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1,
    AArch64_AutoGen_SysRegWrite__seg2,
    AArch64_AutoGen_SysRegWrite__seg3,
    AArch64_AutoGen_SysRegWrite__seg4,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, discardUnit]

end IsaWitness.Std.SysTable.Ssbs
