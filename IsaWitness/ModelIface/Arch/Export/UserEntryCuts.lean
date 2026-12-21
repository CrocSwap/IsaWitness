/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.S3FetchDefs
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptMain
import IsaWitness.ModelIface.Arch.Fetch.Internal.S3Fetch

/-! Actual calls to TakeException on interrupt, instruction abort and misaligned fetch. -/
