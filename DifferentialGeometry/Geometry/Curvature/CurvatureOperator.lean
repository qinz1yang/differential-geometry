module

public import DifferentialGeometry.Geometry.Curvature.RadialOperator
public import DifferentialGeometry.Geometry.Neck.StandardCap.Curvature
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ConstCurvature
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator

@[expose] public section

open DifferentialGeometry.Geometry.Neck

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.Geometry.Curvature
abbrev CurvatureOperator.E3 := EuclideanSpace ℝ (Fin 3)

theorem metric_curvatureOperator_nonnegative (x : DifferentialGeometry.Geometry.Curvature.CurvatureOperator.E3) :
    metricAlgebraicCurvatureTensorAt Neck.metric x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Curvature.CurvatureOperator.E3) := by
  by_cases hx : x = 0
  · subst x
    apply metricAlgebraicCurvatureTensorAt_nonnegative_of_constant_sectional_numerator
      Neck.metric 0 (K := 1 / 2) (by norm_num)
    intro u v
    have hinner (p q : TangentSpace (𝓡 3) (0 : DifferentialGeometry.Geometry.Curvature.CurvatureOperator.E3)) :
        Neck.metric.inner 0 p q = ⟪(show DifferentialGeometry.Geometry.Curvature.CurvatureOperator.E3 from p), (show DifferentialGeometry.Geometry.Curvature.CurvatureOperator.E3 from q)⟫_ℝ := Neck.metric_inner_zero p q
    rw [hinner, hinner, hinner]
    exact Neck.metricRm04_zero u v
  · have hslope : |deriv warpingFunction ‖x‖| ≤ 1 := by
      rw [abs_of_nonneg (deriv_warpingFunction_nonneg (norm_nonneg x))]
      exact deriv_warpingFunction_le_one ‖x‖
    exact metricAlgebraicCurvatureTensorAt_radialBilinearField_nonnegative Neck.metric
      (metric_eventually_radial hx) contDiff_warpingFunction hx
      (warpingFunction_pos (norm_pos_iff.mpr hx))
      (deriv_deriv_warpingFunction_nonpos (norm_nonneg x)) hslope

theorem curvatureOperatorLowerBound_localPullMetric
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N) (f : M → N)
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) (Phi : ℝ → ℝ)
    (hpinch : ∀ x : N, curvatureOperatorLowerBoundAt g x
      (metricAlgebraicCurvatureTensorAt g x) (Phi (metricScalarAt g x))) :
    ∀ x : M, curvatureOperatorLowerBoundAt (localPullMetric g f hf) x
      (metricAlgebraicCurvatureTensorAt (localPullMetric g f hf) x)
      (Phi (metricScalarAt (localPullMetric g f hf) x)) := by
  intro x
  rw [metricScalarAt_localPull, curvatureOperatorLowerBoundAt_localPullMetric_iff]
  exact hpinch (f x)

theorem curvatureOperatorLowerBound_restrictOpen
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (U : TopologicalSpace.Opens M)
    (Phi : ℝ → ℝ)
    (hpinch : ∀ x : M, curvatureOperatorLowerBoundAt g x
      (metricAlgebraicCurvatureTensorAt g x) (Phi (metricScalarAt g x))) :
    ∀ x : U, curvatureOperatorLowerBoundAt (g.restrictOpen U) x
      (metricAlgebraicCurvatureTensorAt (g.restrictOpen U) x)
      (Phi (metricScalarAt (g.restrictOpen U) x)) := by
  rw [← DifferentialGeometry.localPullMetric_subtype_val]
  exact curvatureOperatorLowerBound_localPullMetric g Subtype.val _ Phi hpinch

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem sectional_of_curvatureOperatorLowerBound (g : SmoothRiemannianMetric I M) (q : M)
    {K : ℝ} (hRm : curvatureOperatorLowerBoundAt g q (metricAlgebraicCurvatureTensorAt g q) K) :
    SectionalBoundedBelowAt g q (-K) := by
  intro v w
  have h := hRm 1 (fun _ => 1) (fun _ => v) (fun _ => w)
  simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
    Fin.sum_univ_one, one_mul, metricAlgebraicCurvatureTensorAt_coe] at h
  simp only [metricRm04StandardAt]
  rw [g.symm q w v] at h
  linarith

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem secLower_iff_eigenvalue_lower_bound (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (c : ℝ)
    (U : Set M) :
    SecLower g c U ↔ ∀ y ∈ U, c ≤ leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g y) :=
  secLower_iff_le_leastCurvatureOperatorEigenvalueAt g (by simp [ThreeSpace]) c U

omit [SigmaCompactSpace M] in
theorem secLower_iff_scaled_eigenvalue_lower_bound {a c : ℝ} (ha : 0 < a)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (U : Set M) :
    SecLower (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g) c U ↔
      ∀ y ∈ U, c ≤ leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g) y
        (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
          (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g) y) :=
  secLower_iff_le_leastCurvatureOperatorEigenvalueAt (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g)
    (by simp [ThreeSpace]) c U

omit [SigmaCompactSpace M] in
theorem secLower_of_scaled_eigenvalue_lower_bound {a c : ℝ} (ha : 0 < a)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {U : Set M}
    (h : ∀ y ∈ U, c ≤ leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g) y
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
        (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g) y)) :
    SecLower g (c * a) U :=
  (secLower_scaleMetric_iff ha g U).mp ((secLower_iff_scaled_eigenvalue_lower_bound ha g U).mpr h)


theorem one_le_leastCurvatureOperatorEigenvalueAt_roundMetricSphereThree :
    ∀ y : Sphere 3, 1 ≤ leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) y
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Sphere 3)
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) y) := by
  have hsec : SecLower (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) 1 Set.univ := by
    intro x _ v w
    have harg : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
      funext i
      fin_cases i <;> rfl
    rw [harg, ← metricRm04StandardAt_apply,
      roundMetric_sec_value (E := EuclideanSpace ℝ (Fin 4)) (n := 3) x v w]
    linarith
  intro y
  exact (secLower_iff_eigenvalue_lower_bound
    (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) 1 Set.univ).mp hsec y (Set.mem_univ y)

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureOperatorLowerBoundAt_scaleMetric_smul_iff
    {Q : ℝ} (hQ : 0 < Q) (g g' : SmoothRiemannianMetric I M) (x : M)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) (K : ℝ)
    (hg : g' = scaleMetric (I := I) Q hQ g)
    (hB : (B : Tensor04At (I := I) (M := M) x) = Q • (A : Tensor04At (I := I) (M := M) x)) :
    curvatureOperatorLowerBoundAt (I := I) g' x B (Q⁻¹ * K) ↔
      curvatureOperatorLowerBoundAt (I := I) g x A K := by
  subst hg
  have hBA : B = Q • A := Subtype.ext hB
  rw [hBA, curvatureOperatorLowerBoundAt_scaleMetric, mul_inv_cancel_left₀ hQ.ne']

end

end DifferentialGeometry.Geometry.Curvature
