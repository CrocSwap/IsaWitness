module
public import IsaWitness.Std.Cycle.Proof.S3WBMap
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapTranslate
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemDefs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- At a typed single-copy access, transport the reference WB map to the
actual translating state. No assumption on unrelated descriptors or runs. -/
public theorem relWB_at_call {W : Footprint} {sX u t : State} {va : BitVec 64}
    {size : Nat} {acc : AccessDescriptor} {write aligned : Bool} {ad : AddressDescriptor}
    (hw : WBMap sX) (hg : GapCtx W sX) (hi : ExecInvW W sX u)
    (ha : TypedMem.Access va size acc write)
    (hr : AArch64_TranslateAddress va acc aligned size u = .ok ad t)
    (hf : IsFault ad = false) : NormalWB ad.memattrs := by
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hg.reach
  have hb := (reachExec_execInv H hReach).2.1
  obtain ⟨c, hscope⟩ := inScope_of_execInvW hb hi va acc ha.el0 ha.release.2.1
    ha.release.1 ha.release.2.2
  have hd : acc.read = true ∨ acc.write = true := by
    cases write
    · exact .inl ha.direction
    · exact .inr ha.direction
  exact (wbMap_of_execInvW hw hi).normalWB hscope.toV2
    (Translate.DataKind.ofV1 ha.release.1) hd hr hf

end IsaWitness.Std.Cycle.Proof
