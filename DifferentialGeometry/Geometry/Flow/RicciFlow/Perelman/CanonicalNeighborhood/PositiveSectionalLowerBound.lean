module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
public import DifferentialGeometry.Analysis.Matrix.PosSemidefTrace

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature.DimensionThree (three_bivector_quadratic_realized)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem secLower_of_scaleInvariant_lower_bound
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D)
    {x : M} {t c C : ℝ} {U : Set M} (hQ : 0 < S.scalar t x) (hc : C⁻¹ ≤ c)
    (h : ∀ y ∈ U, c ≤ leastCurvatureOperatorEigenvalueAt (I := Topology.Manifold.ThreeSpaceModel)
      (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) y
      (metricAlgebraicCurvatureTensorAt (I := Topology.Manifold.ThreeSpaceModel) (M := M)
        (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) y)) :
    SecLower (S.base.metric t) (C⁻¹ * S.scalar t x) U := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hscaled : SecLower
      (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) c U :=
    (secLower_iff_le_leastCurvatureOperatorEigenvalueAt
      (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) hdim c U).mpr h
  have hunscaled : SecLower (S.base.metric t) (c * S.scalar t x) U :=
    (secLower_scaleMetric_iff hQ (S.base.metric t) U).mp hscaled
  exact hunscaled.mono (mul_le_mul_of_nonneg_right hc hQ.le)

omit [SigmaCompactSpace M] in
theorem canonicalAlternative_positive_of_scaleInvariant_lower_bound
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D)
    {eps C : ℝ} {x : M} {t : ℝ} {U : Set M}
    (hwhole : U = connectedComponent x) (data : Geometry.Neck.PositiveComponent U)
    {c : ℝ} (hQ : 0 < S.scalar t x) (hc : C⁻¹ ≤ c)
    (h : ∀ y ∈ U, c ≤ leastCurvatureOperatorEigenvalueAt (I := Topology.Manifold.ThreeSpaceModel)
      (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) y
      (metricAlgebraicCurvatureTensorAt (I := Topology.Manifold.ThreeSpaceModel) (M := M)
        (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) y)) :
    Nonempty (CanonicalAlternative S eps C x t U) :=
  ⟨CanonicalAlternative.positive hwhole data
    (secLower_of_scaleInvariant_lower_bound S hQ hc h)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem scalar_nonneg_of_secLower_zero
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D)
    {t : ℝ} {U : Set M} (hsec : SecLower (S.base.metric t) 0 U)
    {x : M} (hx : x ∈ U) :
    0 ≤ S.scalar t x := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hnonnegative : curvatureOperatorLowerBoundAt (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) x⟩ 0 := by
    simpa only [neg_zero, metricAlgebraicCurvatureTensorAt, SolutionFamily.rm04,
      metricRm04_apply] using
      (DimensionThree.secLower_iff_curvatureOperatorLowerBoundAt (S.base.metric t) hdim 0 U).mp hsec x hx
  have hroot := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (I := Topology.Manifold.ThreeSpaceModel) S hdim t x hnonnegative
  have hproduct : 0 ≤ Real.sqrt 3 * S.scalar t x := (Real.sqrt_nonneg _).trans hroot
  exact nonneg_of_mul_nonneg_right hproduct (Real.sqrt_pos.mpr (by norm_num))

omit [SigmaCompactSpace M] in
theorem rmNormSq_le_of_secLower_zero_of_scalar_le
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D)
    {t B : ℝ} {U : Set M} (hsec : SecLower (S.base.metric t) 0 U)
    {x : M} (hx : x ∈ U) (hscalar : S.scalar t x ≤ B) :
    FlowMetricBall.rmNormSq (I := Topology.Manifold.ThreeSpaceModel) S t x ≤ 3 * B ^ 2 := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hnonnegative : curvatureOperatorLowerBoundAt (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) x⟩ 0 := by
    simpa only [neg_zero, metricAlgebraicCurvatureTensorAt, SolutionFamily.rm04,
      metricRm04_apply] using
      (DimensionThree.secLower_iff_curvatureOperatorLowerBoundAt (S.base.metric t) hdim 0 U).mp hsec x hx
  have hroot := (sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (I := Topology.Manifold.ThreeSpaceModel) S hdim t x hnonnegative).trans
    (mul_le_mul_of_nonneg_left hscalar (Real.sqrt_nonneg 3))
  calc
    _ ≤ (Real.sqrt 3 * B) ^ 2 := (Real.sqrt_le_iff.mp hroot).2
    _ = 3 * B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
