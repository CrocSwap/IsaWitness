/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.PtrueData
public import IsaWitness.Forms.Proof.SveV1.P.DupReads
import IsaWitness.Forms.Common.Data3
import IsaWitness.Forms.Kit.Reads
import IsaWitness.Forms.Table.SveV1.AccessGate

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Table.SveV1.AccessGate
open IsaWitness.Forms.Impl.SimdAccess IsaWitness.Forms.Impl.SimdLength
open IsaWitness.Forms.Kit.Reads
set_option autoImplicit false
set_option maxHeartbeats 900000


open IsaWitness.Std.SveV1.Write
theorem writePReads {ls : List Loc} (incl : ∀ l ∈ Cntd.reads, l ∈ ls)
    {n : Nat} (i : Fin 16) (v : BitVec n) (loc : Loc.p i ∈ ls) : (writeP i v).Reads ls := by
  apply setupReads incl
  refine .choose (fun z => .setRegs ?_ .done)
  intro s s' r r' h₀ h₁ l hl
  simp only [List.mem_singleton] at hl
  subst l
  have hp : r._P[i] = r'._P[i] := by
    simpa [Loc.copy] using congrArg (fun rs : Model.Regs => rs._P[i]) (h₁ _ loc)
  simp [updateP, Loc.copy, hp]

namespace Ptrue
open IsaWitness.Std.SveV1.Ptrue

private theorem incl : ∀ l ∈ Cntd.reads, l ∈ readSet := by
  intro l h
  simp [readSet, h]

theorem reads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 1456 [] (body b x)).Reads readSet := by
    apply BtiStep.prefix_reads
    apply vlReads incl
    intro n
    apply sveBody_reads b (finish (destination x) n (width x) x.pattern) incl
    apply setupReads incl
    exact .bump (.choose fun _ => writePReads incl _ _ (by simp [readSet, predicates]))
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

end Ptrue
end IsaWitness.Forms.Impl.Forms.Sve
