module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read00
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read01
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read02
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read03
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read04
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read05
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read06
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read07
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read08
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Read09
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write00
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write01
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write02
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write03
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write04
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write05
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write06
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Write07

/-! `AArch64_AutoGen_SysRegRead` / `AArch64_AutoGen_SysRegWrite` are terminal-safe from a strong state, given the open roots (narrow premise) and the unallocated fallback. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxRecDepth 40000

public section

/-- Every handler without a root lemma: the narrow named premise of decision 142. -/
def openRoots : List SysHandler :=
  openRead00 ++
  openRead01 ++
  openRead02 ++
  openRead03 ++
  openRead04 ++
  openRead05 ++
  openRead06 ++
  openRead07 ++
  openRead08 ++
  openRead09 ++
  openWrite00 ++
  openWrite01 ++
  openWrite02 ++
  openWrite03 ++
  openWrite04 ++
  openWrite05 ++
  openWrite06 ++
  openWrite07

/-- The narrow premise. -/
def OpenRootsOK (W : Footprint) (sX : State) : Prop := ∀ h ∈ openRoots, RootOK W sX h

/-- The dispatcher as a terminal-mode generator callee (`g_known okT`); `hOpen` / `hUnalloc` close by assumption. -/
theorem okT.ArmFull.Functions.AArch64_AutoGen_SysRegRead {W : Footprint} {sX : State} (ctx : SysRegCtx W sX)
    (hOpen : OpenRootsOK W sX)
    (hUnalloc : UnallocOK W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el op0 op1 CRn op2 CRm t) := by
  have sub : ∀ (L : List SysHandler), (∀ h ∈ L, h ∈ openRoots) → ∀ h ∈ L, RootOK W sX h :=
    fun _ hL h hh => hOpen h (hL h hh)
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead
  refine gt_chain (segRead00 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hh))))))))))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead01 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))))))))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead02 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh))))))))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead03 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))))))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead04 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh))))))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead05 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead06 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh))))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead07 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segRead08 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh))))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  exact segRead09 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))))))))) hUnalloc el op0 op1 CRn op2 CRm t ht
/-- The dispatcher as a terminal-mode generator callee (`g_known okT`); `hOpen` / `hUnalloc` close by assumption. -/
theorem okT.ArmFull.Functions.AArch64_AutoGen_SysRegWrite {W : Footprint} {sX : State} (ctx : SysRegCtx W sX)
    (hOpen : OpenRootsOK W sX)
    (hUnalloc : UnallocOK W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) := by
  have sub : ∀ (L : List SysHandler), (∀ h ∈ L, h ∈ openRoots) → ∀ h ∈ L, RootOK W sX h :=
    fun _ hL h hh => hOpen h (hL h hh)
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
  refine gt_chain (segWrite00 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh))))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segWrite01 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segWrite02 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh))))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segWrite03 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segWrite04 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh))))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segWrite05 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hh)))) el op0 op1 CRn op2 CRm t ht) ?_
  refine gt_chain (segWrite06 ctx (sub _ (fun h hh => List.mem_append_left _ (List.mem_append_right _ hh))) el op0 op1 CRn op2 CRm t ht) ?_
  exact segWrite07 ctx (sub _ (fun h hh => List.mem_append_right _ hh)) hUnalloc el op0 op1 CRn op2 CRm t ht
end

end IsaWitness.Std.Cycle.Proof.SysGen
