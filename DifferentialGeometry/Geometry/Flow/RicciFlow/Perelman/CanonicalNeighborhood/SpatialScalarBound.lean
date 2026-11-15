module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckScalarBound

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

theorem exists_scalar_bound_of_curvatureOperator_nonnegative_of_spatialCanonicalWitness :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M), RiemannianMetricComplete g →
      (∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone) →
      ∀ {eps C1 C2 q : ℝ}, eps ≤ eps₀ →
      (∀ x : M, q < metricScalarAt g x →
        ∃ W : SpatialCanonicalWitness g eps C1 C2 x, W.capTubeHasNeckChart eps) →
      ∃ C : ℝ, ∀ x : M, metricScalarAt g x ≤ C := by
  obtain ⟨eta₀, heta₀, hneck⟩ := exists_spatialNeck_scalar_upper_bound.{u}
  refine ⟨eta₀, heta₀, ?_⟩
  intro M _ _ _ _ _ _ g hg hcone eps C1 C2 q heps hW
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g :=
    (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff g).mpr fun x v w =>
      (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        g x hdim).mp (hcone x) v w
  obtain ⟨Cn, hCn⟩ := hneck M g hg hsec
  by_cases hcpt : CompactSpace M
  · obtain ⟨C, hC⟩ := (isCompact_univ.image (metricScalar_smooth g).continuous).bddAbove
    exact ⟨C, fun x => hC ⟨x, mem_univ x, rfl⟩⟩
  refine ⟨max q (max Cn (C2 * Cn)), fun x => ?_⟩
  by_cases hx : metricScalarAt g x ≤ q
  · exact hx.trans (le_max_left _ _)
  obtain ⟨W, hWc⟩ := hW x (lt_of_not_ge hx)
  have hwhole : W.domain.carrier = connectedComponent x → False := by
    intro hwhole
    apply hcpt
    have huniv : W.domain.carrier = univ := by
      rw [hwhole, PreconnectedSpace.connectedComponent_eq_univ]
    exact ⟨huniv ▸ W.domain.compact⟩
  cases halt : W.alternative with
  | neck data =>
    exact (hCn x eps heps data.neck).trans ((le_max_left _ _).trans (le_max_right _ _))
  | cap data deep =>
    obtain ⟨v, nk, hmap⟩ := hWc data deep halt
    have hvtube : v ∈ data.tube := by
      rw [← data.tube_eq]
      refine ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩
      rw [hmap]
      exact nk.center_eq
    have hv : v ∈ W.domain.carrier := by
      rw [data.union_eq]
      exact Or.inr hvtube
    have hRv := hCn v eps heps nk
    have hlow := (W.scalar_bounds v hv).1
    have hC2 : 1 ≤ C2 := W.one_le_comparison_constant
    have hx' : metricScalarAt g x ≤ C2 * metricScalarAt g v := by
      have h1 := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ C2)
      rwa [← mul_assoc, mul_inv_cancel₀ (by linarith : C2 ≠ 0), one_mul] at h1
    exact hx'.trans ((mul_le_mul_of_nonneg_left hRv (by linarith)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  | positive whole data sec => exact (hwhole whole).elim
  | round whole data => exact (hwhole whole).elim

theorem exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives :
    ∃ eta₀ : ℝ, 0 < eta₀ ∧ ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M), RiemannianMetricComplete g →
      (∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone) →
      ∀ {eta C q : ℝ}, eta ≤ eta₀ →
      (∀ x : M, q < metricScalarAt g x →
        Nonempty (SpatialNeck g eta x) ∨
          (∃ w : M, Nonempty (SpatialNeck g eta w) ∧
            metricScalarAt g x ≤ C * metricScalarAt g w) ∨
          ∀ y : M, metricScalarAt g y ≤ C * metricScalarAt g x) →
      ∃ C' : ℝ, ∀ x : M, metricScalarAt g x ≤ C' := by
  obtain ⟨eta₀, heta₀, hneck⟩ := exists_spatialNeck_scalar_upper_bound.{v}
  refine ⟨eta₀, heta₀, ?_⟩
  intro M _ _ _ _ _ _ g hg hcone eta C q heta halt
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g :=
    (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff g).mpr fun x v w =>
      (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        g x hdim).mp (hcone x) v w
  obtain ⟨Cn, hCn⟩ := hneck M g hg hsec
  by_cases hglob : ∃ x : M, q < metricScalarAt g x ∧
      ∀ y : M, metricScalarAt g y ≤ C * metricScalarAt g x
  · obtain ⟨x, -, hx⟩ := hglob
    exact ⟨C * metricScalarAt g x, hx⟩
  push Not at hglob
  refine ⟨max q (max Cn (max C 0 * max Cn 0)), fun x => ?_⟩
  by_cases hx : metricScalarAt g x ≤ q
  · exact hx.trans (le_max_left _ _)
  have hxq := lt_of_not_ge hx
  rcases halt x hxq with hnk | ⟨w, hnk, hw⟩ | hall
  · obtain ⟨nk⟩ := hnk
    exact (hCn x eta heta nk).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨nk⟩ := hnk
    have hRw := hCn w eta heta nk
    have hRw0 : 0 ≤ metricScalarAt g w :=
      metricScalarAt_nonnegative_of_curvatureOperator_nonnegative g w (hcone w)
    have h1 : C * metricScalarAt g w ≤ max C 0 * max Cn 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hRw0).trans
        (mul_le_mul_of_nonneg_left (hRw.trans (le_max_left _ _)) (le_max_right _ _))
    exact hw.trans (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))
  · obtain ⟨y, hy⟩ := hglob x hxq
    exact absurd (hall y) (not_le.mpr hy)

end DifferentialGeometry.Geometry.Neck
