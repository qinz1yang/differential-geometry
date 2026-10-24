/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.CoveredHeightSubdivision

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_triangulation_union_with_halfSpace_faces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {D : Set E} (hD : IsPolyhedron D)
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧ R.space = K.space ∪ D ∧
      IsSubdivision (restrict R K.space) K ∧ (restrict R D).space = D ∧
      ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | a x ≤ r} ∨
        convexHull ℝ (s : Set E) ⊆ {x | r ≤ a x} := by
  obtain ⟨R, hRfin, hspace, hsub, hDspace, -, hfaces⟩ :=
    exists_triangulation_union_with_face_cover_and_halfSpace_faces K hD a r
  exact ⟨R, hRfin, hspace, hsub, hDspace, hfaces⟩

end DifferentialGeometry.Topology.PiecewiseLinear
