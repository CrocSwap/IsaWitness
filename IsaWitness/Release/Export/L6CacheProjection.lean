/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L3A.CacheUpdateProjection
public import IsaWitness.Release.L6.L3A.ZeroFetch

/-! Cache descriptor updates preserve the read projection. A disjoint zero block
preserves the prerequisites for fetching at the next cycle boundary. -/
