/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadContract

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
private theorem runBytesV3_congr_left {s s' : State} (t : State) (h : s'.events = s.events) :
    runBytesV3 s' t = runBytesV3 s t := by
  simp only [runBytesV3, eventDelta, h]

namespace ReadContract
variable {D : State → Prop} (o : ReadContract D)
include o

variable {W : Footprint} {sX : State}
theorem v3_before {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    {Q : α → Prop} (hx : ∀ s, ExecInvW W sX s → Runs x s (fun a t => Q a ∧ Frame s t))
    (hk : ∀ a, Q a → BytesV3 W sX P (k a)) : BytesV3 W sX P (x >>= k) := by
  intro s v t inv hr
  obtain ⟨a, u, ox, ok⟩ := bind_ok_elim hr
  obtain ⟨a', u', he, ha, hf⟩ := hx s inv
  rw [ox] at he
  cases he
  have hu : ExecInvW W sX u := o.same hf.1 hf.2.1 hf.2.2.2.2.2.2 inv
  obtain ⟨ht, hp, hb⟩ := hk a ha u v t hu ok
  exact ⟨ht, (EventsPrefix.of_eq hf.2.2.1).trans hp, fun y => by
    rw [← runBytesV3_congr_left t hf.2.2.1]; exact hb y⟩

theorem v3_draw {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : FrameOk x) (hk : ∀ a, BytesV3 W sX P (k a)) : BytesV3 W sX P (x >>= k) := by
  refine v3_before o (Q := fun _ => True) ?_ (fun a _ => hk a)
  intro s _
  obtain ⟨v, t, h, f⟩ := hx s
  exact ⟨v, t, h, trivial, f⟩

theorem v3_false {α : Type} {P : VByte → Prop} {x : SailM Bool} {k : Bool → SailM α}
    (hx : ∀ s, ExecInvW W sX s → Runs x s (fun b t => b = false ∧ Frame s t))
    (hk : BytesV3 W sX P (k false)) : BytesV3 W sX P (x >>= k) :=
  v3_before o (Q := fun b => b = false) hx (fun _ h => h.symm ▸ hk)

end ReadContract

variable (o : ReadOpen)
include o

variable {W : Footprint} {sX : State}
theorem v3_before {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    {Q : α → Prop} (hx : ∀ s, ExecInvW W sX s → Runs x s (fun a t => Q a ∧ Frame s t))
    (hk : ∀ a, Q a → BytesV3 W sX P (k a)) : BytesV3 W sX P (x >>= k) :=
  ReadContract.v3_before o.asContract hx hk

theorem v3_draw {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : FrameOk x) (hk : ∀ a, BytesV3 W sX P (k a)) : BytesV3 W sX P (x >>= k) :=
  ReadContract.v3_draw o.asContract hx hk

theorem v3_false {α : Type} {P : VByte → Prop} {x : SailM Bool} {k : Bool → SailM α}
    (hx : ∀ s, ExecInvW W sX s → Runs x s (fun b t => b = false ∧ Frame s t))
    (hk : BytesV3 W sX P (k false)) : BytesV3 W sX P (x >>= k) :=
  ReadContract.v3_false o.asContract hx hk

end IsaWitness.Std.Leak.TypedMem
