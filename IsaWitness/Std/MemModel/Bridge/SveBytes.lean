/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.Std.MemModel.Bridge.ByteAccess

@[expose] public section
namespace IsaWitness.Std.MemModel.Bridge.SveBytes
open Thread Sail.ConcurrencyInterfaceV1
set_option autoImplicit false

-- The old access and log functions with armCls fixed and the added fields left at false.
def oldAccess (w : Bool) (l : List (Nat × BitVec 8)) (k : Explicit_access_kind)
    (acc inst : Nat) : List BAcc :=
  l.map fun p =>
    { isWrite := w, addr := BitVec.ofNat 64 p.1, val := p.2, acc, inst,
      acq := !w && k.strength == .AS_rel_or_acq, acqPC := !w && k.strength == .AS_acq_rcpc,
      rel := w && k.strength != .AS_normal, excl := k.variety == .AV_exclusive,
      atomic := k.variety == .AV_atomic_rmw || k.variety == .AV_atomic_rmw_noret,
      discarded := k.variety == .AV_atomic_rmw_noret }

def oldLog : List Sail.ConcurrencyInterfaceV1.Event → Std.ExtHashMap Nat (BitVec 8) →
    Nat → Nat → List BAcc
  | [], _, _, _ => []
  | .memRead _ _ _ (.AK_ifetch _) _ :: es, m, acc, inst => oldLog es m acc (inst + 1)
  | .memRead pa size _ kd _ :: es, m, acc, inst =>
    match armCls kd with
    | some k =>
      oldAccess false (readList m pa size) k acc inst ++ oldLog es m (acc + 1) inst
    | none => oldLog es m acc inst
  | e@(.memWrite pa size _ kd (some v) _) :: es, m, acc, inst =>
    match armCls kd with
    | some k =>
      oldAccess true (writeList pa size v) k acc inst ++
        oldLog es (applyEvent m e) (acc + 1) inst
    | none => oldLog es (applyEvent m e) acc inst
  | e :: es, m, acc, inst => oldLog es (applyEvent m e) acc inst

abbrev AK := Access_kind ArmFull.arm_acc_type
abbrev LogEvent := Sail.ConcurrencyInterfaceV1.Event

def erase (b : BAcc) : BAcc := { b with dropsReadHazard := false, isScalableRead := false, dropsWriteHazard := false, ntRead := false }

/-- Project the source kind of each read byte, using none for a write byte. -/
def origins : LogEvent → List (Option AK)
  | .memRead _ n _ kd _ =>
    if (armCls kd).isSome then List.replicate n (some kd) else []
  | .memWrite _ n _ kd (some _) _ =>
    if (armCls kd).isSome then List.replicate n none else []
  | _ => []

def marked : Option AK → Bool
  | some (.AK_arch (.SAcc_SVE _)) | some (.AK_arch (.SAcc_SME _))
  | some (.AK_arch (.SAcc_NT_SVE _)) | some (.AK_arch (.SAcc_NT_SME _)) => true
  | some (.AK_arch (.SAcc_ASIMD streaming)) | some (.AK_arch (.SAcc_NT_ASIMD streaming)) => streaming
  | _ => false

private theorem kind_eq (kd : AK) : sveKind kd = marked (some kd) := by
  cases kd with
  | AK_arch t => cases t <;> rfl
  | _ => rfl

def scalable : Option AK → Bool
  | some (.AK_arch (.SAcc_SVE _)) | some (.AK_arch (.SAcc_SME _))
  | some (.AK_arch (.SAcc_NT_SVE _)) | some (.AK_arch (.SAcc_NT_SME _)) => true
  | _ => false

private theorem scalable_eq (kd : AK) : scalableKind kd = scalable (some kd) := by
  cases kd with
  | AK_arch t => cases t <;> rfl
  | _ => rfl

private theorem erase_access (w : Bool) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (a i : Nat) (s t u : Bool) :
    (bytesOfAccess w l k a i s t u).map erase = oldAccess w l k a i := by
  rw [bytesOfAccess, List.map_map]
  rfl

private theorem flags_access (w : Bool) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (a i : Nat) (s t u : Bool) :
    (bytesOfAccess w l k a i s t u).map BAcc.dropsReadHazard =
      List.replicate l.length (!w && s) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.length_cons, List.replicate_succ, ← ih]
    rfl

private theorem scalable_access (w : Bool) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (a i : Nat) (s t u : Bool) :
    (bytesOfAccess w l k a i s t u).map BAcc.isScalableRead =
      List.replicate l.length (!w && t) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.length_cons, List.replicate_succ, ← ih]
    rfl

/-- Erasure preserves every old byte and both marks agree with their source kinds. -/
theorem both_spec : ∀ (es : List LogEvent) (m : Std.ExtHashMap Nat (BitVec 8)) (a i : Nat),
    (bytesOfLog armCls es m a i).map erase = oldLog es m a i ∧
    (bytesOfLog armCls es m a i).map BAcc.dropsReadHazard = (es.flatMap origins).map marked ∧
    (bytesOfLog armCls es m a i).map BAcc.isScalableRead = (es.flatMap origins).map scalable
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | e :: es, m, a, i => by
    cases e with
    | memRead pa n va kd tag =>
      cases kd with
      | AK_ifetch _ => exact both_spec es m a (i+1)
      | _ =>
        simp only [bytesOfLog, oldLog, List.flatMap_cons, origins]
        split
        · rename_i k h
          obtain ⟨he, hf, hg⟩ := both_spec es m (a+1) i
          simp [h, List.map_append, erase_access, flags_access, scalable_access, he, hf, hg, readList, kind_eq, scalable_eq]
        · rename_i h
          simpa only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            using both_spec es m a i
    | memWrite pa n va kd v tag =>
      cases v with
      | none => exact both_spec es (applyEvent m _) a i
      | some v =>
        simp only [bytesOfLog, oldLog, List.flatMap_cons, origins]
        split
        · rename_i k h
          obtain ⟨he, hf, hg⟩ := both_spec es (applyEvent m (.memWrite pa n va kd (some v) tag)) (a+1) i
          simp [h, List.map_append, erase_access, flags_access, scalable_access, he, hf, hg, writeList, marked, scalable]
        · rename_i h
          simpa only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            using both_spec es (applyEvent m (.memWrite pa n va kd (some v) tag)) a i
    | _ => exact both_spec es (applyEvent m _) a i

/-- Erasure recovers every old byte in order and each flag says exactly whether its source is an SVE, SME or streaming ASIMD read. -/
theorem bytes_spec : ∀ (es : List LogEvent) (m : Std.ExtHashMap Nat (BitVec 8)) (a i : Nat),
    (bytesOfLog armCls es m a i).map erase = oldLog es m a i ∧
    (bytesOfLog armCls es m a i).map BAcc.dropsReadHazard = (es.flatMap origins).map marked := by
  intro es m a i
  obtain ⟨he, hf, _⟩ := both_spec es m a i
  exact ⟨he, hf⟩

open ArmFull ArmFull.Functions

/-- The mark covers exactly SVE, SME and streaming ASIMD descriptors. -/
theorem descriptor (d : AccessDescriptor) :
    sveKind (AccessDescriptor_to_Access_kind d) = true ↔
      d.acctype = .AccessType_SVE ∨ d.acctype = .AccessType_SME ∨
        (d.acctype = .AccessType_ASIMD ∧ d.streamingsve = true) := by
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt d <;> rcases d with ⟨t⟩ <;> cases t <;> skip
  all_goals
    simp only [reduceCtorEq, false_or, true_or, false_and, true_and] <;>
      first
      | exact Iff.rfl
      | exact ⟨fun _ => trivial, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, False.elim⟩

/-- Only SVE and SME descriptors yield scalable kinds, regardless of streaming mode. -/
theorem scalable_descriptor (d : AccessDescriptor) :
    scalableKind (AccessDescriptor_to_Access_kind d) = true ↔
      d.acctype = .AccessType_SVE ∨ d.acctype = .AccessType_SME := by
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt d <;> rcases d with ⟨t⟩ <;> cases t <;> skip
  all_goals
    simp only [reduceCtorEq, false_or, true_or] <;>
      first
      | exact ⟨fun _ => trivial, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, False.elim⟩

end IsaWitness.Std.MemModel.Bridge.SveBytes
