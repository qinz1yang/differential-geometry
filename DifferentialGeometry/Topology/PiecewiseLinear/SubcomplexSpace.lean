/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.FaceInterior
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplement
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
import DifferentialGeometry.Topology.SimplicialComplex.GeometricCompactness

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsSubcomplexSpace (R : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
  (restrict R P).space = P

theorem isSubcomplexSpace_of_faces_subset (R A : Geometry.SimplicialComplex ℝ E)
    (hAR : A.faces ⊆ R.faces) : IsSubcomplexSpace R A.space := by
  rw [IsSubcomplexSpace, restrict_space_eq_inter_of_faces_subset R R A subset_rfl hAR]
  exact inter_eq_right.mpr (space_mono_of_faces_subset hAR)

theorem isSubcomplexSpace_inter {R : Geometry.SimplicialComplex ℝ E} {P Q : Set E}
    (hP : IsSubcomplexSpace R P) (hQ : IsSubcomplexSpace R Q) :
    IsSubcomplexSpace R (P ∩ Q) := by
  rw [IsSubcomplexSpace]
  have hP' : (restrict R P).space = P := hP
  have hQ' : (restrict R Q).space = Q := hQ
  have h := restrict_space_eq_inter_of_faces_subset R (restrict R P) (restrict R Q)
    (restrict_faces_subset R P) (restrict_faces_subset R Q)
  simpa only [hQ', restrict_restrict, hP'] using h

theorem isSubcomplexSpace_iUnion {R : Geometry.SimplicialComplex ℝ E} {I : Type*}
    {P : I → Set E} (hP : ∀ i, IsSubcomplexSpace R (P i)) :
    IsSubcomplexSpace R (⋃ i, P i) := by
  rw [IsSubcomplexSpace]
  refine Subset.antisymm (restrict_space_subset R _) (iUnion_subset fun i => ?_)
  exact (hP i).symm.subset.trans (restrict_space_mono (subset_iUnion P i))

private theorem closure_space_sdiff_space_eq_subcomplexGeneratedBy'
    (K A B : Geometry.SimplicialComplex ℝ E) [Finite A.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) :
    closure (A.space \ B.space) = (subcomplexGeneratedBy A B.facesᶜ).space := by
  let R := subcomplexGeneratedBy A B.facesᶜ
  have : Finite R.faces := (subcomplexGeneratedBy_faces_finite A B.facesᶜ).to_subtype
  apply Subset.antisymm
  · apply closure_minimal ?_
      (DifferentialGeometry.Topology.SimplicialComplex.isCompact_geometricSpace R).isClosed
    rintro x ⟨hxA, hxB⟩
    obtain ⟨s, hs, hxs⟩ := A.mem_space_iff.mp hxA
    have hsB : s ∉ B.faces := fun h => hxB (B.convexHull_subset_space h hxs)
    exact R.convexHull_subset_space
      ⟨s, ⟨hs, hsB⟩, Finset.Subset.rfl, A.nonempty_of_mem_faces hs⟩ hxs
  · intro x hx
    obtain ⟨s, ⟨t, ht, hst, -⟩, hxs⟩ := R.mem_space_iff.mp hx
    have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.mpr hst) hxs
    apply closure_mono (s := openSimplex t) ?_
      (convexHull_subset_closure_openSimplex (A.nonempty_of_mem_faces ht.1) hxt)
    intro y hy
    exact ⟨A.convexHull_subset_space ht.1 (openSimplex_subset_convexHull t hy),
      notMem_space_of_notMem_faces hB (hA ht.1) ht.2 hy⟩

theorem isSubcomplexSpace_closure_sdiff {R : Geometry.SimplicialComplex ℝ E} [Finite R.faces]
    {P Q : Set E} (hP : IsSubcomplexSpace R P) (hQ : IsSubcomplexSpace R Q) :
    IsSubcomplexSpace R (closure (P \ Q)) := by
  let A := restrict R P
  let B := restrict R Q
  let G := subcomplexGeneratedBy A B.facesᶜ
  let _ : Finite A.faces := (restrict_faces_finite R P).to_subtype
  have hAR : A.faces ⊆ R.faces := restrict_faces_subset R P
  have hBR : B.faces ⊆ R.faces := restrict_faces_subset R Q
  have hGR : G.faces ⊆ R.faces :=
    (subcomplexGeneratedBy_faces_subset A B.facesᶜ).trans hAR
  have hG : closure (P \ Q) = G.space := by
    rw [← hP, ← hQ]
    exact closure_space_sdiff_space_eq_subcomplexGeneratedBy' R A B hAR hBR
  rw [IsSubcomplexSpace, hG]
  exact isSubcomplexSpace_of_faces_subset R G hGR

theorem isSubcomplexSpace_frontier {R : Geometry.SimplicialComplex ℝ E} [Finite R.faces]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsSubcomplexSpace R P) :
    IsSubcomplexSpace R (frontier P) := by
  let A := restrict R P
  let _ : Finite A.faces := (restrict_faces_finite R P).to_subtype
  have hP' : A.space = P := hP
  have h := restrict_space_frontier_of_faces_subset R A (restrict_faces_subset R P)
  simpa only [A, IsSubcomplexSpace, hP'] using h

end DifferentialGeometry.Topology.PiecewiseLinear
