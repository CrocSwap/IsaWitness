/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
public import IsaWitness.Std.Forms.Sve.Mask.ActiveRun
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.Memory.Defs.MemStep
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open MemStep ReadyBtiStep

theorem config {s : State} (h : MemReady s) : ExecutionConfig s.regs :=
  ⟨h.el0, h.nRW, h.aa64el0, h.noAArch32Above, h.implementationParameters⟩

theorem ready {s t : State} (h : MemReady s) (eq : t.regs = s.regs) : MemReady t := by
  constructor <;> rw [eq]
  · exact h.el0
  · exact h.nRW
  · exact h.noAArch32Above
  · exact h.aa64el0
  · exact h.securityEncoding
  · exact h.implementationParameters

theorem descriptor_run {p : Nat} (mask : BitVec p) (w : Nat) (op : MemOp) (tag : Bool)
    (m : AccessDescriptor → Bool → SailM Unit) (k : AccessDescriptor → Bool → Prog)
    (s : State) (h : MemReady s) (valid : w ∈ [8,16,32,64])
    (tail : ∀ d active (t : State), t.regs = s.regs → m d active t = (k d active).run t) :
    (CreateAccDescSVE op false true tag >>= fun d => AnyActiveElement mask w >>= m d) s =
      (Mem.accSVEProgV2 op false true tag fun d => k d (Mask.anyActive mask w)).run s := by
  have hw : (w : Int) ∈ [8,16,32,64] := by simp at valid ⊢; omega
  simp only [Mem.accSVEProgV2_run, bind, EStateM.bind, Mem.createAccDescSVE_runV2 op false true tag s h,
    Mask.anyActive_run mask w _ hw]
  apply tail
  rw [skipState_regs]
  rfl

end IsaWitness.Std.Forms.Sve.Bytes
end
