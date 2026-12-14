module
public import IsaWitness.Forms.Proof.SveV1.B.Loop

public section
namespace IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
open IsaWitness.Std IsaWitness.Std.SveV1.Bytes IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 12000
variable {ld : Bool} {ks : List Nat}

namespace Effects
theorem choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (member : site ∈ ks) (safe : u.Safe) (h : ∀ v, Effects ld ks (k v)) :
    Effects ld ks (.choose site u k) :=
  ⟨.choose fun v => (h v).writes, .choose fun v => (h v).callsOk,
   .choose member fun v => (h v).choices, .choose fun v => (h v).kinds, safe, fun v => (h v).draws⟩

theorem peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, Effects ld ks (k v)) : Effects ld ks (.peek f k) :=
  ⟨.peek fun v => (h v).writes, .peek fun v => (h v).callsOk,
   .peek fun v => (h v).choices, .peek fun v => (h v).kinds, fun v => (h v).draws⟩

theorem sized {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, Effects ld ks (k v)) : Effects ld ks (readSized f k) := by
  have a := peek (f := f) h
  exact ⟨.test (Kit.Writes.Rules.lengthSetup true a.writes)
      (Kit.Writes.Rules.lengthSetup false a.writes),
    .test (Kit.Calls.Rules.lengthSetup true a.callsOk) (Kit.Calls.Rules.lengthSetup
        false a.callsOk),
    .test (Kit.Choices.Rules.lengthSetup true a.choices) (Kit.Choices.Rules.lengthSetup
        false a.choices),
    .test (Kit.Raises.Rules.lengthSetup true a.kinds) (Kit.Raises.Rules.lengthSetup false a.kinds),
    Kit.Draws.Rules.lengthSetup true a.draws, Kit.Draws.Rules.lengthSetup false a.draws⟩

theorem descriptor (op : MemOp) (tag : Bool) {k : AccessDescriptor → Prog}
    (site : 769 ∈ ks) (h : ∀ d, Effects ld ks (k d)) :
    Effects ld ks (accSVEProgV2 op false true tag k) := by
  unfold accSVEProgV2
  apply choose (u := .model .AccessDescriptor) site Kit.Draws.Rules.pure_AccessDescriptor
  intro seed
  have v := peek (f := accSVEV2 op false true tag seed) h
  exact ⟨.skip v.writes,.skip v.callsOk,.skip v.choices,.skip v.kinds,v.draws⟩

private theorem aligned {p : Prog} (h : Effects ld ks p) :
    Effects ld ks (IsaWitness.Std.LdstKit.spCheckProg p) :=
  ⟨.bump (.skip (.test (.call fun _ => h.writes) h.writes)),
    .bump (.skip (.test (.call (fun _ => by simp [calls, Call.kind, Exc.kind]) fun _ =>
        h.callsOk) h.callsOk)),
    .bump (.skip (.test (.call fun _ => h.choices) h.choices)),
    .bump (.skip (.test (.call fun _ => h.kinds) h.kinds)), (fun _ => h.draws), h.draws⟩

theorem base (rn : BitVec 5) (active : Bool) {idle fetch : Prog} (site : 514 ∈ ks)
    (a : Effects ld ks idle) (b : Effects ld ks fetch) :
    Effects ld ks (selectBase rn active idle fetch) := by
  unfold selectBase
  split
  · split
    · exact choose site trivial fun check => by split; exact aligned a; exact a
    · exact a
  · split
    · exact aligned b
    · exact b

theorem store_ok {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    Effects false ks (store mask src w lanes addr acc) :=
  ⟨storeWritesProof ..,storeCalls _ _ _ _ _ _ (by decide),
    storeChoices ..,storeRaises ..,storeDraws ..⟩

theorem load_ok {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (site : 514 ∈ ks) : Effects true ks (load mask zt lanes addr acc data result) :=
  ⟨loadWritesProof _ _ _ _ _ _ _ (by simp [loadWrites]),
    loadCalls _ _ _ _ _ _ _ (by decide),loadChoices _ _ _ _ _ _ _ site,loadRaises ..,loadDraws ..⟩
end Effects
end IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
