module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NormalWBMA
public import IsaWitness.Std.Arch.Translate.Internal.L2.SveTopAddr

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- The same alternative supplies both the successful translation and the
assigned memory class. The data kind includes SVE, and alignment is arbitrary. -/
public theorem WBMap.normalWB {u t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {aligned : Bool} {size : Int} {ad : AddressDescriptor}
    (hw : WBMap u) (hi : InScopeV2 u va acc c) (hk : DataKind acc.acctype)
    (hd : acc.read = true ∨ acc.write = true)
    (hr : AArch64_TranslateAddress va acc aligned size u = .ok ad t)
    (hf : IsFault ad = false) : NormalWB ad.memattrs := by
  obtain ⟨ad', t', he, alt, ha, _, hag, hclass, _⟩ :=
    Translate.Proof.translateAddress_with_classV2 hi hi.kind aligned size
  rw [hr] at he
  cases he
  have hn : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases hk with h | h | h <;> rw [h] <;> rfl
  have hs := hag.2
  cases ho : alt.outcome with
  | ok pa a ng gp =>
    obtain ⟨hc, hm⟩ := hw va c hi.cfg _ hn hd alt ha pa a ng gp ho
    rw [ho] at hclass
    exact (normalWB_iff_mair (hclass hc)).mpr hm
  | fault k l =>
    rw [ho] at hs
    have hcode : ad.fault.statuscode = k.code := hs.1
    unfold IsFault at hf
    rw [hcode] at hf
    cases k <;> contradiction

end IsaWitness.Std.Leak
