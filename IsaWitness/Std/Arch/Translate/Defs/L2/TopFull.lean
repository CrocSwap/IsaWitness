module
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.Std.Arch.Translate.Defs.L2.S1Top

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.TopFull` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.TopFull`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- From any state with `s0`'s registers, `m` succeeds, keeps the frame, and its value satisfies `Q`. -/
def RegsQ {α : Type} (m : SailM α) (s0 : State) (Q : α → Prop) : Prop :=
  ∀ t : State, t.regs = s0.regs → ∃ v u, m t = .ok v u ∧ Frame t u ∧ Q v

/-- What `AArch64_FullTranslate` returns, against a spec outcome (`Agrees` without the virtual address, which
`AArch64_TranslateAddress` sets afterwards). -/
def FullOut (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (o : Outcome) (ad : AddressDescriptor) :
    Prop :=
  match o with
  | .ok pa a _ _ => ad.fault.statuscode = Fault.Fault_None ∧ ad.paddress.address.toNat = pa ∧
    ad.paddress.paspace = PASpace.PAS_NonSecure ∧ AttrsAgree s va c a ad.memattrs
  | .fault k l => ad.fault.statuscode = k.code ∧ ad.fault.level = l ∧ ad.fault.access = acc ∧
    ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf = .GPCF_None

end IsaWitness.Std.Translate.Proof
