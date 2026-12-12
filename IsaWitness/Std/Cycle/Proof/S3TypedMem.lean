module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemReach
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
import IsaWitness.Std.Arch.Translate.Internal.PropsAddr
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.StorePair
import all IsaWitness.Std.Kit.Translate.Internal.Equiv

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {write aligned : Bool} {c : Translate.Cfg}

theorem Unchanged.exec (h : Unchanged s t) (regs : t.regs = s.regs) (inv : ExecInvW W sX s) :
    ExecInvW W sX t := execInvW_same regs h.mem h.tags inv

theorem Access.scope (a : Access va n acc write) (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) :
    ∃ c, Translate.InScope s va acc c :=
  inScope_of_execInvW ram inv va acc a.el0 a.release.2.1 a.release.1 a.release.2.2

theorem Access.nonfetch (a : Access va n acc write) (b : Bool) :
    (Translate.accessOf acc b).fetch = false := by
  have h := a.release.1
  rcases h with h | h <;> simp only [Translate.accessOf,h] <;> rfl

theorem Access.physicalPage (a : Access va n acc write) {m : Translate.PhysMem} {ac : Translate.Access}
    {alt : Translate.Alt} (hmem : alt ∈ (Translate.translate c m ac va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {ng gp : Bool} (ok : alt.outcome = .ok pa attrs ng gp) :
    pa % 4096 + n ≤ 4096 := by
  have kept := Translate.offsetKept c m ac va alt pa attrs ng gp hmem ok
  have dvd : 4096 ∣ 2 ^ Translate.granuleBits c.tgx := by
    simpa using Nat.pow_dvd_pow 2 (Translate.granuleBits_ge c.tgx)
  rw [← Nat.mod_mod_of_dvd pa dvd, kept, Nat.mod_mod_of_dvd _ dvd]
  exact a.page

/-- Obtain RAM for precisely the bytes used by this successful alternative. -/
theorem Access.backed (a : Access va n acc write) (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (cfg : Translate.cfgAt s va = some c) {alt : Translate.Alt}
    (hmem : alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc aligned) va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {ng gp : Bool} (ok : alt.outcome = .ok pa attrs ng gp) :
    (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
      ∀ i < n, ((Translate.applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome :=
  takenInv_pageBacked ram (takenInv_of_execInvW inv) cfg (inv.1.1.2.2.2.2.1 va)
    (a.nonfetch aligned) hmem ok (a.physicalPage hmem ok)

theorem afterRead (inv : ExecInvW W sX s) (cfg : Translate.cfgAt s va = some c)
    {v : BitVec (n * 8)} (post : ReadPost s
      (Translate.translate c (Translate.memOf s) (Translate.accessOf acc aligned) va) c.ee n v t) :
    ExecInvW W sX t ∧ t.tags = s.tags :=
  ⟨execInvW_readPostNT inv cfg post,readPost_tags post⟩

theorem Access.afterWrite (a : Access va n acc true) (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (cfg : Translate.cfgAt s va = some c) {v : BitVec (8 * n)}
    (post : PairPost s (Translate.translate c (Translate.memOf s) (Translate.accessOf acc aligned) va)
      c.ee n v t) : ExecInvW W sX t ∧ t.tags = s.tags := by
  have tags : t.tags = s.tags := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := post
    exact ht
  refine ⟨execInvW_pairPost ram inv cfg (a.nonfetch aligned) a.direction ?_ post tags,tags⟩
  intro alt ha pa attrs ng gp ok i hi
  have page := a.physicalPage ha ok
  omega

end
end IsaWitness.Std.Leak.TypedMem
