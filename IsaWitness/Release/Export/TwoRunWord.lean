/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleBaseline
public import IsaWitness.Release.TwoRun.CycleFetch
public import IsaWitness.Release.TwoRun.NoPerfPmu
public import IsaWitness.Release.TwoRun.AluWord
public import IsaWitness.Release.TwoRun.FetchReadySame
public import IsaWitness.Release.TwoRun.InScopeOwn
/-! Single-instruction register operations and transfer of fetch readiness. -/
public section
namespace IsaWitness.Release.Export.TwoRunWord
export IsaWitness.Release.TwoRun.AluWord (AluBase AluStepInv aluBase_stepInv)
export IsaWitness.Release.TwoRun (CodePublicAt PmuOff)
end IsaWitness.Release.Export.TwoRunWord
