module

public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.NormalDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Boundary

theorem mfderiv_pos_of_boundary_min_of_range {m : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {z : M → ℝ} {y : M} (hy : I.IsBoundaryPoint y)
    (hrange : range I = {v : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ v 0})
    (hz : ContMDiffAt I 𝓘(ℝ, ℝ) 1 z y)
    (hmin : ∀ x, 0 ≤ z x) (hzero : z y = 0)
    (hne : mfderiv I 𝓘(ℝ, ℝ) z y ≠ 0)
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : 0 < v 0) :
    0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) z y v) := by
  have hzd : MDifferentiableAt I 𝓘(ℝ, ℝ) z y :=
    hz.mdifferentiableAt (by simp)
  have hψ0 : (extChartAt I y y) 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff (I := I)).mp hy
    rw [hrange] at h
    have hsub := frontier_le_subset_eq (continuous_const (y := (0 : ℝ)))
      ((EuclideanSpace.proj (0 : Fin (m + 1))).continuous) h
    exact hsub.symm
  have hnonneg : ∀ w : EuclideanSpace ℝ (Fin (m + 1)), 0 ≤ w 0 →
      (0 : ℝ) ≤ (mfderiv I 𝓘(ℝ, ℝ) z y :
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) w := by
    intro w hw
    have hD := hzd.hasMFDerivAt.2
    have hmin' : IsLocalMinOn (writtenInExtChartAt I 𝓘(ℝ, ℝ) y z)
        (range I) (extChartAt I y y) := by
      refine Filter.Eventually.of_forall fun q => ?_
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        comp_apply, id_eq, extChartAt_to_inv]
      rw [hzero]
      exact hmin _
    have hcone : w ∈ posTangentConeAt (range I) (extChartAt I y y) := by
      apply mem_posTangentConeAt_of_segment_subset
      refine I.convex_range.segment_subset
        (extChartAt_target_subset_range y (mem_extChartAt_target y)) ?_
      rw [hrange]
      change 0 ≤ (extChartAt I y y + w) 0
      rw [PiLp.add_apply, hψ0, zero_add]
      exact hw
    exact hmin'.hasFDerivWithinAt_nonneg hD hcone
  exact DifferentialGeometry.Topology.Manifold.SmoothApproximation.pos_of_nonneg_on_halfSpace
    hnonneg hne hv

theorem mfderiv_pos_of_boundary_min {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
    [IsManifold (𝓡∂ (m + 1)) ∞ M] {z : M → ℝ} {y : M}
    (hy : (𝓡∂ (m + 1)).IsBoundaryPoint y)
    (hz : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) 1 z y)
    (hmin : ∀ x, 0 ≤ z x) (hzero : z y = 0)
    (hne : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) z y ≠ 0)
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : 0 < v 0) :
    0 < (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) z y v) :=
  mfderiv_pos_of_boundary_min_of_range hy
    (range_modelWithCornersEuclideanHalfSpace (m + 1)) hz hmin hzero hne hv

end DifferentialGeometry.Geometry.Boundary
