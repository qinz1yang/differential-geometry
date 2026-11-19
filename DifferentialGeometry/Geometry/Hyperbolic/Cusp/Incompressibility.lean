/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.FundamentalGroup

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

theorem slice_injective {H : FiniteVolumeHyperbolicModel}
    (Tr : HyperbolicTruncation H) (i : Fin Tr.count)
    (r : EuclideanHalfSpace 1) (x : DifferentialGeometry.Topology.Torus) :
    Function.Injective
      (FundamentalGroup.map ((Tr.continuousCuspMap i).comp (cuspSlice r)) x) := by
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp]
  exact (Tr.continuousCuspMap_fundamentalGroup_injective i (x, r)).comp
    (cuspSlice_fundamentalGroup_bijective r x).injective

theorem boundary_incompressible {H : FiniteVolumeHyperbolicModel}
    (Tr : HyperbolicTruncation H) : Tr.boundary.incompressible := by
  intro i x
  exact Tr.boundaryMap_injective_of_zero_slice i x
    (Tr.slice_injective i DifferentialGeometry.Topology.ThreeManifold.halfZero x)

end DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation
