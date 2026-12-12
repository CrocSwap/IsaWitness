/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import IsaWitness.Std.Kit.Memory.Internal.NewAccDescShape
public import IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import IsaWitness.Std.Model.ModelGenRun

@[expose] public section

/-! # `CreateAccDescSVE` in every streaming mode (decisions 260, 266)

`CreateAccDescSVE memop nontemporal contiguous tagchecked` at EL0, for any `PSTATE.SM`. It is the SIMD&FP
descriptor construction with the kind `SVE` and the `contiguous` flag:

* `GenMPAMatEL`'s `AccessType_SVE` arm is its `AccessType_ASIMD` arm (the streaming label `InSM` from `PSTATE.SM`
  under `FEAT_SME`), so the MPAM label is `mpamASIMD0` (`genMPAMatEL_sve_eq_asimd`);
* the model's `IMPLEMENTATION_DEFINED` "No tag checking of SIMD&FP loads and stores in Streaming SVE mode" is false
  (`noStreamingTagSuppression`), so `tagchecked` is kept in streaming mode too.

`accSVEV2` is the descriptor, `createAccDescSVE_runV2` the run and `accSVEProgV2` the program form. The streaming
bit is `streaming r` (`FEAT_SME` and `PSTATE.SM = 1`). The `PSTATE.SM = 0` form (`accSVE0`) is kept. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep
set_option autoImplicit false

namespace IsaWitness.Std.Mem

theorem genMPAMatEL_sve_eq_asimd (el : BitVec 2) :
    GenMPAMatEL .AccessType_SVE el = GenMPAMatEL .AccessType_ASIMD el := by
  unfold GenMPAMatEL
  rfl

theorem genMPAMcurEL_sve_eq_asimd : GenMPAMcurEL .AccessType_SVE = GenMPAMcurEL .AccessType_ASIMD := by
  unfold GenMPAMcurEL
  simp only [genMPAMatEL_sve_eq_asimd]

theorem createAccDescSVE_eqV2 (memop : MemOp) (nontemporal contiguous tagchecked : Bool) :
    CreateAccDescSVE memop nontemporal contiguous tagchecked =
      asimdDescriptorModel memop nontemporal tagchecked
        (fun d => { d with acctype := .AccessType_SVE, contiguous := contiguous }) := by
  simp only [CreateAccDescSVE, asimdDescriptorModel, newAccDesc_shape, Undef.run, ModelGen.run_AccessDescriptor, accASIMD,
    accGPR, bind_assoc, pure_bind, noStreamingTagSuppression, ite_self, genMPAMcurEL_sve_eq_asimd]
  rfl

/-- **`CreateAccDescSVE` at EL0, any `PSTATE.SM`.** -/
theorem createAccDescSVE_runV2 (memop : MemOp) (nontemporal contiguous tagchecked : Bool)
    (s : State) (ready : MemReady s) :
    CreateAccDescSVE memop nontemporal contiguous tagchecked s =
      .ok (accSVEV2 memop nontemporal contiguous tagchecked (adDraw s) s.regs)
        (skipState (accVectorSites s.regs) (bumpState 769 s)) := by
  rw [createAccDescSVE_eqV2]
  exact asimdDescriptorModel_run memop nontemporal tagchecked _ s ready

theorem accSVEProgV2_run (memop : MemOp) (nontemporal contiguous tagchecked : Bool)
    (k : AccessDescriptor → Prog) (s : State) :
    (accSVEProgV2 memop nontemporal contiguous tagchecked k).run s =
      (k (accSVEV2 memop nontemporal contiguous tagchecked (adDraw s) s.regs)).run
        (skipState (accVectorSites s.regs) (bumpState 769 s)) := by
  simp only [accSVEProgV2, Prog.run_choose, Undef.run, ModelGen.run_AccessDescriptor, adDraw_eq, Prog.run_skip,
    Prog.run_peek, bump_regs, skipState_regs]

/-- The descriptor's streaming bit is the state's streaming mode. -/
theorem accSVEV2_streamingsve (memop : MemOp) (nontemporal contiguous tagchecked : Bool) (seed : AccessDescriptor)
    (r : Regs) : (accSVEV2 memop nontemporal contiguous tagchecked seed r).streamingsve = streaming r := rfl

/-- `tagchecked` is kept in every streaming mode. -/
theorem accSVEV2_tagchecked (memop : MemOp) (nontemporal contiguous tagchecked : Bool) (seed : AccessDescriptor)
    (r : Regs) : (accSVEV2 memop nontemporal contiguous tagchecked seed r).tagchecked = tagchecked := rfl

end IsaWitness.Std.Mem
