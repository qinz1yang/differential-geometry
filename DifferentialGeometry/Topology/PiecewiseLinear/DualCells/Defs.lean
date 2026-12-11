/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLink

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem isConeBase_upperLink (K : Geometry.SimplicialComplex ℝ E) {e : Finset E}
    (he : e ∈ K.faces) : IsConeBase (e.centroid ℝ id) (upperLink K e) :=
  (isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (upperLink_faces_subset_geometricLink K he)

open Classical in
noncomputable def dualCell (K : Geometry.SimplicialComplex ℝ E) (e : Finset E)
    (he : e ∈ K.faces) : Geometry.SimplicialComplex ℝ E :=
  coneComplex (isConeBase_upperLink K he)

open Classical in
noncomputable def splittingDisk (K : Geometry.SimplicialComplex ℝ E) (e : Finset E)
    (he : e ∈ K.faces) : Geometry.SimplicialComplex ℝ E :=
  starComplex (barycentricSubdivision (dualCell K e he)) (e.centroid ℝ id)

open Classical in
noncomputable def graphDualCell (K L : Geometry.SimplicialComplex ℝ E) (v : E) :
    Geometry.SimplicialComplex ℝ E :=
  restrict (derivedNeighborhood K L) (closedStar (barycentricSubdivision K) v)

end DifferentialGeometry.Topology.PiecewiseLinear
