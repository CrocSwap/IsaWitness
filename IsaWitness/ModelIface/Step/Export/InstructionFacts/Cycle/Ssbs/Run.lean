/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0865
public import ArmFull.Fn.M1548
public import ArmFull.Fn.M1552
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Debug.Defs.SysTablePmu
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.Ssbs.Run

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Ssbs.Run
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem read :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      (t : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))
      (s : IsaWitness.Std.State),
      @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                s).PSTATE.EL
          ArmFull.Functions.EL0 →
        @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit)
          (ArmFull.Functions.AArch64_SysRegRead
            (@OfNat.ofNat.{0} Int (nat_lit 3) (@instOfNat (nat_lit 3)))
            (@OfNat.ofNat.{0} Int (nat_lit 3) (@instOfNat (nat_lit 3)))
            (@OfNat.ofNat.{0} Int (nat_lit 4) (@instOfNat (nat_lit 4)))
            (@OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2)))
            (@OfNat.ofNat.{0} Int (nat_lit 6) (@instOfNat (nat_lit 6)))
            (@Nat.cast.{0} Int instNatCastInt
              (@BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) t))
            s)
          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit Unit.unit
            (have __src :=
              IsaWitness.Std.skipState
                (@List.cons.{0} Nat
                  (@OfNat.ofNat.{0} Nat (nat_lit 2895) (instOfNatNat (nat_lit 2895)))
                  (@List.cons.{0} Nat
                    (@OfNat.ofNat.{0} Nat (nat_lit 2896) (instOfNatNat (nat_lit 2896)))
                    (@List.nil.{0} Nat)))
                s;
            @Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
              (IsaWitness.Std.Forms.AddSubShift.writeX64 t
                (@HAppend.hAppend.{0, 0, 0}
                  (BitVec
                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                      (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))
                  (BitVec
                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                        (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                      (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
                  (@BitVec.instHAppendHAddNat
                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                      (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))
                  (@HAppend.hAppend.{0, 0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51))))
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    (BitVec
                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                        (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (@BitVec.instHAppendHAddNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          s).PSTATE.SSBS)
                  (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))
                    (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))
              (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull __src)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull __src)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull __src)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull __src)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull __src)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull __src)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull __src))) :=
  @_root_.IsaWitness.Std.SysTable.Ssbs.read

theorem write :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      (t : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))
      (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        have v :=
          IsaWitness.Std.skipState
            (@HAppend.hAppend.{0, 0, 0} (List.{0} Nat) (List.{0} Nat) (List.{0} Nat)
              (@instHAppendOfAppend.{0} (List.{0} Nat) (@List.instAppend.{0} Nat))
              (@HAppend.hAppend.{0, 0, 0} (List.{0} Nat) (List.{0} Nat) (List.{0} Nat)
                (@instHAppendOfAppend.{0} (List.{0} Nat) (@List.instAppend.{0} Nat))
                (@List.cons.{0} Nat
                  (@OfNat.ofNat.{0} Nat (nat_lit 2897) (instOfNatNat (nat_lit 2897)))
                  (@List.nil.{0} Nat))
                (IsaWitness.Std.SysTable.pmuMaskSites
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)))
              (@List.cons.{0} Nat
                (@OfNat.ofNat.{0} Nat (nat_lit 2898) (instOfNatNat (nat_lit 2898)))
                (@List.cons.{0} Nat
                  (@OfNat.ofNat.{0} Nat (nat_lit 2899) (instOfNatNat (nat_lit 2899)))
                  (@List.nil.{0} Nat))))
            s;
        have x :=
          @ite.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (@Eq.{1} Nat
              (@BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) t)
              (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
            (instDecidableEqNat
              (@BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) t)
              (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
            (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
              (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
            (@Option.getD.{0}
              (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (@GetElem?.getElem?.{0, 0, 0}
                (Vector.{0}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                Nat (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (fun
                    (x :
                      Vector.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                    (i : Nat) =>
                  @LT.lt.{0} Nat instLTNat i
                    (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                (@instGetElem?OfGetElemOfDecidable.{0, 0, 0}
                  (Vector.{0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                  Nat (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (fun
                      (x :
                        Vector.{0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                      (i : Nat) =>
                    @LT.lt.{0} Nat instLTNat i
                      (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                  (@Vector.instGetElemNatLt.{0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                  fun
                    (xs :
                      Vector.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                    (i : Nat) =>
                  i.decLt (@OfNat.ofNat.{0} Nat (nat_lit 31) (instOfNatNat (nat_lit 31))))
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v).gpr
                (@BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) t))
              (@OfNat.ofNat.{0}
                (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (nat_lit 0)
                (@BitVec.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (nat_lit 0))));
        @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit)
          (ArmFull.Functions.AArch64_SysRegWrite
            (@OfNat.ofNat.{0} Int (nat_lit 3) (@instOfNat (nat_lit 3)))
            (@OfNat.ofNat.{0} Int (nat_lit 3) (@instOfNat (nat_lit 3)))
            (@OfNat.ofNat.{0} Int (nat_lit 4) (@instOfNat (nat_lit 4)))
            (@OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2)))
            (@OfNat.ofNat.{0} Int (nat_lit 6) (@instOfNat (nat_lit 6)))
            (@Nat.cast.{0} Int instNatCastInt
              (@BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) t))
            s)
          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit Unit.unit
            (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
              (have __src :=
                @Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v;
              { gpr := __src.gpr,
                __emulator_termination_opcode := __src.__emulator_termination_opcode,
                PMEVCNTSVR_EL1 := __src.PMEVCNTSVR_EL1, SPESampleCounter := __src.SPESampleCounter,
                SPERecordData := __src.SPERecordData, SP_EL3 := __src.SP_EL3,
                SP_EL2 := __src.SP_EL2, SP_EL1 := __src.SP_EL1, SP_EL0 := __src.SP_EL0,
                __mpam_vpmr_max := __src.__mpam_vpmr_max, __BranchTaken := __src.__BranchTaken,
                Branchtypetaken := __src.Branchtypetaken, __ThisInstrEnc := __src.__ThisInstrEnc,
                __SPE_LFSR := __src.__SPE_LFSR, SPESampleOpType := __src.SPESampleOpType,
                TSTATE := __src.TSTATE, FPSR := __src.FPSR, FPCR := __src.FPCR, _ZT0 := __src._ZT0,
                _ZA := __src._ZA, _FFR := __src._FFR, _P := __src._P, _Z := __src._Z,
                BTypeCompatible := __src.BTypeCompatible, BTypeNext := __src.BTypeNext,
                RC := __src.RC, PhysicalCount := __src.PhysicalCount, _PC := __src._PC,
                ShouldAdvanceSS := __src.ShouldAdvanceSS, ShouldAdvanceIT := __src.ShouldAdvanceIT,
                PSTATE :=
                  have __src :=
                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                        v).PSTATE;
                  { N := __src.N, Z := __src.Z, C := __src.C, V := __src.V, D := __src.D,
                    A := __src.A, I := __src.I, F := __src.F, EXLOCK := __src.EXLOCK,
                    PAN := __src.PAN, UAO := __src.UAO, DIT := __src.DIT, TCO := __src.TCO,
                    PM := __src.PM, PPEND := __src.PPEND, BTYPE := __src.BTYPE, ZA := __src.ZA,
                    SM := __src.SM, ALLINT := __src.ALLINT, SS := __src.SS, IL := __src.IL,
                    EL := __src.EL, nRW := __src.nRW, SP := __src.SP, Q := __src.Q, GE := __src.GE,
                    SSBS :=
                      @BitVec.setWidth
                        (@List.length.{0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                          (@List.cons.{0}
                            (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                            (@Sail.BitVec.access
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) x
                              (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))
                            (@List.nil.{0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                        (Sail.BitVec.join1
                          (@List.cons.{0}
                            (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                            (@Sail.BitVec.access
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) x
                              (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))
                            (@List.nil.{0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))),
                    IT := __src.IT, J := __src.J, T := __src.T, E := __src.E, M := __src.M },
                PMULastThresholdValue := __src.PMULastThresholdValue,
                PMUEventAccumulator := __src.PMUEventAccumulator,
                VariantImplemented := __src.VariantImplemented, FeatureImpl := __src.FeatureImpl,
                bank_BitVec_32 := __src.bank_BitVec_32,
                bank_Vector_BitVec_32_16 := __src.bank_Vector_BitVec_32_16,
                bank_Vector_BitVec_32_4 := __src.bank_Vector_BitVec_32_4,
                bank_Vector_BitVec_64_32 := __src.bank_Vector_BitVec_64_32,
                bank_BitVec_64 := __src.bank_BitVec_64,
                bank_Vector_BitVec_64_16 := __src.bank_Vector_BitVec_64_16,
                bank_Vector_BitVec_64_4 := __src.bank_Vector_BitVec_64_4,
                bank_Vector_BitVec_32_31 := __src.bank_Vector_BitVec_32_31,
                bank_Bool := __src.bank_Bool, bank_Int := __src.bank_Int,
                bank_BitVec_1 := __src.bank_BitVec_1, bank_BitVec_56 := __src.bank_BitVec_56,
                bank_BitVec_16 := __src.bank_BitVec_16, bank_BitVec_4 := __src.bank_BitVec_4,
                bank_BitVec_128 := __src.bank_BitVec_128,
                bank_Vector_Bool_32 := __src.bank_Vector_Bool_32,
                bank_Vector_BitVec_64_64 := __src.bank_Vector_BitVec_64_64,
                bank_Option_InterruptID := __src.bank_Option_InterruptID,
                bank_BitVec_8 := __src.bank_BitVec_8, bank_BitVec_2 := __src.bank_BitVec_2,
                bank_Vector_BitVec_64_7 := __src.bank_Vector_BitVec_64_7,
                bank_Signal := __src.bank_Signal })
              (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull v))) :=
  @_root_.IsaWitness.Std.SysTable.Ssbs.write

theorem imm :
    ∀ (x : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (s : IsaWitness.Std.State),
      @Eq.{1}
        (EStateM.Result.{0} (Sail.Error ArmFull.exception)
          (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
          Unit)
        (ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr
          ArmFull.PSTATEField.PSTATEField_SSBS x s)
        (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
          (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
          Unit Unit.unit
          (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
            (have __src :=
              @Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s;
            { gpr := __src.gpr,
              __emulator_termination_opcode := __src.__emulator_termination_opcode,
              PMEVCNTSVR_EL1 := __src.PMEVCNTSVR_EL1, SPESampleCounter := __src.SPESampleCounter,
              SPERecordData := __src.SPERecordData, SP_EL3 := __src.SP_EL3, SP_EL2 := __src.SP_EL2,
              SP_EL1 := __src.SP_EL1, SP_EL0 := __src.SP_EL0,
              __mpam_vpmr_max := __src.__mpam_vpmr_max, __BranchTaken := __src.__BranchTaken,
              Branchtypetaken := __src.Branchtypetaken, __ThisInstrEnc := __src.__ThisInstrEnc,
              __SPE_LFSR := __src.__SPE_LFSR, SPESampleOpType := __src.SPESampleOpType,
              TSTATE := __src.TSTATE, FPSR := __src.FPSR, FPCR := __src.FPCR, _ZT0 := __src._ZT0,
              _ZA := __src._ZA, _FFR := __src._FFR, _P := __src._P, _Z := __src._Z,
              BTypeCompatible := __src.BTypeCompatible, BTypeNext := __src.BTypeNext,
              RC := __src.RC, PhysicalCount := __src.PhysicalCount, _PC := __src._PC,
              ShouldAdvanceSS := __src.ShouldAdvanceSS, ShouldAdvanceIT := __src.ShouldAdvanceIT,
              PSTATE :=
                have __src :=
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                      s).PSTATE;
                { N := __src.N, Z := __src.Z, C := __src.C, V := __src.V, D := __src.D,
                  A := __src.A, I := __src.I, F := __src.F, EXLOCK := __src.EXLOCK,
                  PAN := __src.PAN, UAO := __src.UAO, DIT := __src.DIT, TCO := __src.TCO,
                  PM := __src.PM, PPEND := __src.PPEND, BTYPE := __src.BTYPE, ZA := __src.ZA,
                  SM := __src.SM, ALLINT := __src.ALLINT, SS := __src.SS, IL := __src.IL,
                  EL := __src.EL, nRW := __src.nRW, SP := __src.SP, Q := __src.Q, GE := __src.GE,
                  SSBS :=
                    @BitVec.setWidth
                      (@List.length.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                        (@List.cons.{0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                          (@Sail.BitVec.access
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) x
                            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                          (@List.nil.{0}
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                      (Sail.BitVec.join1
                        (@List.cons.{0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                          (@Sail.BitVec.access
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) x
                            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                          (@List.nil.{0}
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))),
                  IT := __src.IT, J := __src.J, T := __src.T, E := __src.E, M := __src.M },
              PMULastThresholdValue := __src.PMULastThresholdValue,
              PMUEventAccumulator := __src.PMUEventAccumulator,
              VariantImplemented := __src.VariantImplemented, FeatureImpl := __src.FeatureImpl,
              bank_BitVec_32 := __src.bank_BitVec_32,
              bank_Vector_BitVec_32_16 := __src.bank_Vector_BitVec_32_16,
              bank_Vector_BitVec_32_4 := __src.bank_Vector_BitVec_32_4,
              bank_Vector_BitVec_64_32 := __src.bank_Vector_BitVec_64_32,
              bank_BitVec_64 := __src.bank_BitVec_64,
              bank_Vector_BitVec_64_16 := __src.bank_Vector_BitVec_64_16,
              bank_Vector_BitVec_64_4 := __src.bank_Vector_BitVec_64_4,
              bank_Vector_BitVec_32_31 := __src.bank_Vector_BitVec_32_31,
              bank_Bool := __src.bank_Bool, bank_Int := __src.bank_Int,
              bank_BitVec_1 := __src.bank_BitVec_1, bank_BitVec_56 := __src.bank_BitVec_56,
              bank_BitVec_16 := __src.bank_BitVec_16, bank_BitVec_4 := __src.bank_BitVec_4,
              bank_BitVec_128 := __src.bank_BitVec_128,
              bank_Vector_Bool_32 := __src.bank_Vector_Bool_32,
              bank_Vector_BitVec_64_64 := __src.bank_Vector_BitVec_64_64,
              bank_Option_InterruptID := __src.bank_Option_InterruptID,
              bank_BitVec_8 := __src.bank_BitVec_8, bank_BitVec_2 := __src.bank_BitVec_2,
              bank_Vector_BitVec_64_7 := __src.bank_Vector_BitVec_64_7,
              bank_Signal := __src.bank_Signal })
            (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))) :=
  @_root_.IsaWitness.Std.SysTable.Ssbs.imm

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Ssbs.Run
