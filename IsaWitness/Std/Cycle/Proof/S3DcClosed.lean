module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedV2
import IsaWitness.Std.Arch.Translate.Internal.L2.DcS1Closed
import IsaWitness.Std.Cycle.Proof.DcVa.DcContracts
import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
import IsaWitness.Std.Cycle.Proof.DcVa.DcZvaFrame

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate.Proof DcVa

/-- Cache translation and the DC ZVA store frame from the reachable gap context. -/
public theorem dcLeavesResV2_proved : DcLeavesResV2 := by
  intro W sX hC
  exact ⟨dcTranslate_contract s1translate_cache hC,
    dcZeroTranslate_contract s1translate_cache hC,
    zvaStoreFrame_of_scope s1translate_cache hC (dcZero_scope hC)⟩

end IsaWitness.Std.Cycle.Proof
