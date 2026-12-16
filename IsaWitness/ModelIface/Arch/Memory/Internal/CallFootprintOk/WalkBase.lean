/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.NoRet
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.WalkBase`: `cfg5Proj` base lemmas (`PAMax`, `BlockBBM`, `GranuleProtectionCheck`)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- Projection onto the 5 locations where `memCallWrites` overlaps `cfgLocs`. -/
def cfg5Proj (s : State) :=
  (s.regs.TSTATE, s.regs.bank_BitVec_64 .MDSCR_EL1,
   s.regs.bank_Int .NUM_BREAKPOINTS, s.regs.bank_Int .NUM_WATCHPOINTS,
   s.regs.bank_Int .«__num_ctx_breakpoints»)

theorem abort_cfg5 (va : BitVec 64) (fault : FaultRecord) :
    Preserves cfg5Proj (AArch64_Abort va fault) :=
  fun s v t h => (abort_noRet va fault s v t h).elim

theorem a32Abort_cfg5 (va : BitVec 32) (fault : FaultRecord) :
    Preserves cfg5Proj (AArch32_Abort va fault) :=
  fun s v t h => (a32Abort_noRet va fault s v t h).elim

theorem takeExc_cfg5 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    Preserves cfg5Proj (AArch64_TakeException el rec ret off) :=
  fun s v t h => (takeExc_noRet el rec ret off s v t h).elim

theorem failTx_cfg5 (cause : TMFailure) (retry : Bool) :
    Preserves cfg5Proj (FailTransaction cause retry) :=
  fun s v t h => (failTx_noRet cause retry s v t h).elim

theorem paMax_cfg5 (u : Unit) :
    Preserves cfg5Proj (AArch64_PAMax u) := by
  intro s v t h
  unfold AArch64_PAMax __IMPDEF_integer ImpDefInt at h
  simp only [beq_iff_eq, String.reduceEq, ↓reduceIte, bind, EStateM.bind, readReg,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    ArmFull.assert, PreSail.assert] at h
  split at h
  · rename_i a heq
    split at heq
    · simp only [EStateM.pure] at heq; cases heq; cases h; rfl
    · simp only [throw] at heq; cases heq
  · cases h

source_success_projection_frame haveBlockBBM_cfg5 :
  fun (u : Unit) => HaveBlockBBM u using cfg5Proj

theorem blockBBM_cfg5 (u : Unit) :
    Preserves cfg5Proj (AArch64_BlockBBMSupportLevel u) := by
  intro s v t h
  have h1 : (__IMPDEF_integer "Block BBM support level" : SailM Int) =
      readReg Register.__block_bbm_implemented := by
    unfold __IMPDEF_integer ImpDefInt
    simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  unfold AArch64_BlockBBMSupportLevel at h
  rw [h1] at h
  have hbbm : Preserves cfg5Proj (do
      let w__0 ← HaveBlockBBM ()
      if (!w__0 : Bool) then __UNKNOWN_integer ()
      else readReg Register.__block_bbm_implemented) := by
    refine bind_preserves cfg5Proj _ _ (haveBlockBBM_cfg5 ()) (fun b => ?_)
    split
    · intro a r a' hr
      unfold __UNKNOWN_integer undefined_int_at PreSail.undefined_int_at PreSail.chooseAt at hr
      simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, get, getThe, MonadStateOf.get,
        EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        pure, EStateM.pure] at hr
      cases hr; rfl
    · intro a r a' hr
      simp only [readReg, PreSail.readReg, get, getThe, MonadStateOf.get] at hr
      cases hr; rfl
  exact hbbm s v t h

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.paMax_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.blockBBM_cfg5" in
source_success_projection_frame gpc_cfg5 :
  fun (ad : AddressDescriptor) (acc : AccessDescriptor) =>
    GranuleProtectionCheck ad acc using cfg5Proj

end IsaWitness.Std.Mem.CallFootprintOk
