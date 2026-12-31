/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Far
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Syndrome
public import IsaWitness.Arch.Interface.SveV1.M
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Undefined
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Memory
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Poll
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Prefix
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Ends
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Descriptor
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Physical
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Leak
set_option autoImplicit false

/-- The actual V3 projection preserves address, width, direction and order for SVE bytes. -/
theorem actualTrace : TraceFacts dataVATraceV3 where
  append := dataVATraceV3_append
  bytes := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change dataVATraceV3 ([a.event] ++ xs.map ByteAccess.event) = _
      rw [dataVATraceV3_append, ih]
      cases a with
      | mk va pa byte store stream tag nt => cases nt <;> cases store <;> rfl

/-- Ordinary byte stores have no tag update. They still count as explicit data writes. -/
theorem loggedProjection (a : ByteAccess) :
    dataVATraceV3 [a.logged] = dataVATraceV3 [a.event] ∧
    dataVATraceV3 [a.logged] = [(some a.va.toNat, 1, a.store)] := by
  cases a with
  | mk va pa byte store stream tag nt => cases nt <;> cases store <;> exact ⟨rfl, rfl⟩

theorem loggedRows (xs : List ByteAccess) :
    dataVATraceV3 (xs.map ByteAccess.logged) =
      xs.map (fun a => (some a.va.toNat, 1, a.store)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change dataVATraceV3 ([a.logged] ++ xs.map ByteAccess.logged) = _
    rw [dataVATraceV3_append, ih, (loggedProjection a).2]
    rfl

end IsaWitness.Std.SveV1
