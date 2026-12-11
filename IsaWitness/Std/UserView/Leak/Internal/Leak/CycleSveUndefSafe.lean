/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Cntd
public import IsaWitness.Std.Kit.SveAccess.Control
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.SimdControlFacts

public section
namespace IsaWitness.Std.Leak
open Sail ArmFull IsaWitness.Std SimdAccess SveAccess SveCount SimdControlFacts
open IsaWitness.Std.Forms.Sve.Cntd
set_option autoImplicit false
set_option maxRecDepth 12000

private theorem safeControl : ControlClosed ProgUndefSafe :=
  ⟨fun h k => ⟨h, k⟩, id⟩

private theorem safeTrap (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    ProgUndefSafe (enterTrap kind code target) := by
  unfold enterTrap
  exact ⟨(by intro l s; exact ⟨_, rfl⟩), fun _ =>
    ⟨(by intro l s; exact ⟨_, rfl⟩), fun _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

private theorem safeEod (bti : Bool) {p : Prog} (safe : ProgUndefSafe p) :
    ProgUndefSafe (EodCases.eodW bti p) := by
  cases bti
  · exact safe
  · exact ⟨fun _ => safe, safe⟩

private theorem safeFinish (x : Fields) : ProgUndefSafe (finish x.imm4 x.pattern x.rd) := by
  have result : ProgUndefSafe (GprResult.prog [1743] x.rd (countValue x.imm4 x.pattern)) :=
    trivial
  exact safeControl.test (SimdControlFacts.lengthSetup safeControl true result)
    (SimdControlFacts.lengthSetup safeControl false result)

theorem cntdCasesUndefSafe (c : Case Fields) (inCases : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix form.seeIndex [] (body bti x)) :=
    safeControl.test (test := fun s => available s.regs) (safeEod bti (checkSVE_closed safeControl safeTrap (fun _ _ => trivial)
      trivial (safeFinish x))) (safeEod bti (p := undef) trivial)
  change c ∈ EodCases.cases body form.seeIndex [] at inCases
  rcases List.mem_cons.mp inCases with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

end IsaWitness.Std.Leak
end
