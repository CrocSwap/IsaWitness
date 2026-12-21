/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_0
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.PairRetrySupplyDefs
public import IsaWitness.ModelIface.Step.Decode.Memory.ScalarLdpSupplyDefs
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarLdpSupply
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairRetrySupply

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.Export.CardAbort
set_option autoImplicit false

theorem abortUserProjection_through_userEnd :
    ∀ [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
      [hEnd : IsaWitness.ModelIface.Step.UserEndFrame.Facts] {s tE : IsaWitness.Std.State}
      {c : IsaWitness.Std.Translate.Cfg} {acc : ArmFull.AccessDescriptor} {aligned : Bool}
      {va : BitVec (64 : Nat)},
      IsaWitness.Std.Translate.Proof.AbortUserProjectionReady s c acc aligned va tE →
        Eq.{1} (ArmFull.Register.ShouldAdvanceIT.get s.regs) Bool.false →
          Eq.{1} s.regs.__ThisInstrEnc ArmFull.__InstrEnc.__A64 →
            Exists.{1} fun (t : IsaWitness.Std.State) =>
              And (Eq.{1} (IsaWitness.Std.UserView.userEnd tE) (EStateM.Result.ok.{0} Unit.unit t))
                (IsaWitness.Std.Translate.Proof.AbortUserProjection s c acc aligned va t) :=
  @_root_.IsaWitness.Std.Translate.Proof.abortUserProjection_through_userEnd

theorem storePost_physFrame :
    ∀ {s s' : IsaWitness.Std.State} {r : IsaWitness.Std.Translate.Result} {ee : Bool} {n : Nat}
      {v : BitVec (HMul.hMul.{0, 0, 0} (8 : Nat) n)},
      IsaWitness.Std.Mem.Store.StorePost s r ee n v s' →
        Exists.{1} fun (alt : IsaWitness.Std.Translate.Alt) =>
          And (Membership.mem.{0, 0} r.alts alt)
            (Exists.{1} fun (pa : Nat) =>
              Exists.{1} fun (a : IsaWitness.Std.Translate.Attrs) =>
                Exists.{1} fun (g : Bool) =>
                  Exists.{1} fun (p : Bool) =>
                    And (Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok pa a g p))
                      (And (Eq.{1} s'.regs s.regs)
                        (And
                          (∀ (j : Nat),
                            LT.lt.{0} j n →
                              Eq.{1} (Std.ExtHashMap.get?.{0, 0} s'.mem (HAdd.hAdd.{0, 0, 0} pa j))
                                (Option.some.{0}
                                  (BitVec.extractLsb' (HMul.hMul.{0, 0, 0} (8 : Nat) j) (8 : Nat)
                                    v)))
                          (∀ (q : Nat),
                            Not (And (LE.le.{0} pa q) (LT.lt.{0} q (HAdd.hAdd.{0, 0, 0} pa n))) →
                              (∀ (lu : IsaWitness.Std.Translate.LeafUpdate),
                                  Eq.{1} alt.update (Option.some.{0} lu) →
                                    Not
                                      (And (LE.le.{0} lu.addr q)
                                        (LT.lt.{0} q (HAdd.hAdd.{0, 0, 0} lu.addr (8 : Nat))))) →
                                Eq.{1} (Std.ExtHashMap.get?.{0, 0} s'.mem q)
                                  (Std.ExtHashMap.get?.{0, 0} s.mem q))))) :=
  @_root_.IsaWitness.Std.Translate.Proof.storePost_physFrame

theorem readPost_physFrame :
    ∀ {s s' : IsaWitness.Std.State} {r : IsaWitness.Std.Translate.Result} {ee : Bool} {n : Nat}
      {v : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))},
      IsaWitness.Std.Mem.Store.ReadPost s r ee n v s' →
        Exists.{1} fun (alt : IsaWitness.Std.Translate.Alt) =>
          And (Membership.mem.{0, 0} r.alts alt)
            (Exists.{1} fun (pa : Nat) =>
              Exists.{1} fun (a : IsaWitness.Std.Translate.Attrs) =>
                Exists.{1} fun (g : Bool) =>
                  Exists.{1} fun (p : Bool) =>
                    And (Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok pa a g p))
                      (And (Eq.{1} s'.regs s.regs)
                        (∀ (q : Nat),
                          (∀ (lu : IsaWitness.Std.Translate.LeafUpdate),
                              Eq.{1} alt.update (Option.some.{0} lu) →
                                Not
                                  (And (LE.le.{0} lu.addr q)
                                    (LT.lt.{0} q (HAdd.hAdd.{0, 0, 0} lu.addr (8 : Nat))))) →
                            Eq.{1} (Std.ExtHashMap.get?.{0, 0} s'.mem q)
                              (Std.ExtHashMap.get?.{0, 0} s.mem q)))) :=
  @_root_.IsaWitness.Std.Translate.Proof.readPost_physFrame

open IsaWitness.Std.Translate.Proof in
/-- The content of `AbortUserProjection`. -/
theorem abortUserProjection_iff {s t : State} {c : Cfg} {acc : AccessDescriptor}
    {aligned : Bool} {va : BitVec 64} :
    AbortUserProjection s c acc aligned va t ↔
    ∃ (el : BitVec 2) (alt : Alt),
      (el = 1#2 ∨ el = 2#2) ∧
      alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts ∧
      (∃ kind level, alt.outcome = .fault kind level) ∧
      t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      SavedUserSpsr s.regs (t.regs.bank_BitVec_64 (spsrOf el)) ∧
      (∀ i : Fin 31, t.regs.gpr[i] = s.regs.gpr[i]) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 ∧
      t.regs.FPCR = s.regs.FPCR ∧
      t.regs.FPSR = s.regs.FPSR ∧
      (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      t.mem = applyUpdate c.ee s.mem alt.update ∧
      t.tags = s.tags ∧
      (∀ q : Nat, (∀ lu, alt.update = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) →
        t.mem.get? q = s.mem.get? q) :=
  Iff.rfl

end IsaWitness.ModelIface.Step.Export.CardAbort
end
