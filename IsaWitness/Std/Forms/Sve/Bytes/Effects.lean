/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Effect
import all IsaWitness.Std.Forms.Sve.Bytes.Effect
import all IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Std.Kit.UserView.Liftable
public import IsaWitness.Std.Kit.SimdControlFacts

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open UserView SimdAccess LdstKit SimdControlFacts
namespace effects

variable {ld : Bool} {ks : List Nat}

theorem closed : ControlClosed (effects ld ks) :=
  ⟨fun h k => ⟨.test h.1 k.1, .test h.2.1 k.2.1, .test h.2.2 k.2.2⟩,
   fun h => ⟨.bump h.1, .bump h.2.1, .bump h.2.2⟩⟩

theorem setup {p : Prog} (h : effects ld ks p) :
    effects ld ks (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  closed.test (SimdControlFacts.lengthSetup closed true h) (SimdControlFacts.lengthSetup closed false h)

theorem choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (member : site ∈ ks) (h : ∀ v, effects ld ks (k v)) : effects ld ks (.choose site u k) :=
  ⟨.choose fun v => (h v).1, .choose fun v => (h v).2.1, .choose member fun v => (h v).2.2⟩

theorem peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, effects ld ks (k v)) : effects ld ks (.peek f k) :=
  ⟨.peek fun v => (h v).1, .peek fun v => (h v).2.1, .peek fun v => (h v).2.2⟩

theorem sized {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, effects ld ks (k v)) : effects ld ks (readSized f k) :=
  setup (peek h)

theorem descriptor (op : MemOp) (tag : Bool) {k : AccessDescriptor → Prog}
    (site : 769 ∈ ks) (h : ∀ d, effects ld ks (k d)) :
    effects ld ks (Mem.accSVEProgV2 op false true tag k) := by
  unfold Mem.accSVEProgV2
  apply choose site
  intro seed
  have v := peek (f := Mem.accSVEV2 op false true tag seed) h
  exact ⟨.skip v.1, .skip v.2.1, .skip v.2.2⟩

private theorem aligned {p : Prog} (h : effects ld ks p) : effects ld ks (spCheckProg p) := by
  unfold spCheckProg
  exact ⟨.bump (.skip (.test (.call fun _ => h.1) h.1)),
    .bump (.skip (.test (.call (by intro; simp [calls, Call.kind, Exc.kind]) fun _ => h.2.1) h.2.1)),
    .bump (.skip (.test (.call fun _ => h.2.2) h.2.2))⟩

theorem base (rn : BitVec 5) (active : Bool) {idle fetch : Prog} (site : 514 ∈ ks)
    (a : effects ld ks idle) (b : effects ld ks fetch) :
    effects ld ks (selectBase rn active idle fetch) := by
  unfold selectBase
  split
  · split
    · exact choose site fun check => by split; exact aligned a; exact a
    · exact a
  · split
    · exact aligned b
    · exact b

end effects

end IsaWitness.Std.Forms.Sve.Bytes
end
