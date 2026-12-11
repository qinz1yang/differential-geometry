module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem metric_gram_isAlgCurvForm (g : SmoothRiemannianMetric I M)
    (x : M) (K : ℝ) :
    IsAlgCurvForm (fun u v w z : TangentSpace I x =>
      K * (g.inner x u z * g.inner x v w - g.inner x u w * g.inner x v z)) where
  add_left := by
    intro u u' v w z
    simp only [map_add, add_apply]
    ring
  smul_left := by
    intro c u v w z
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  anti_first := by intros; ring
  anti_last := by intros; ring
  bianchi := by
    intro u v w z
    simp only [g.symm x]
    ring

theorem metricRm04StandardAt_eq_of_constant_sectional_numerator
    (g : SmoothRiemannianMetric I M) (x : M) (K : ℝ)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u =
        K * (g.inner x u u * g.inner x v v - g.inner x u v ^ 2))
    (u v w z : TangentSpace I x) :
    metricRm04StandardAt g x u v w z =
      K * (g.inner x u z * g.inner x v w - g.inner x u w * g.inner x v z) := by
  have hAlg : IsAlgCurvForm (fun a b c d : TangentSpace I x =>
      metricRm04StandardAt g x a b c d) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  apply hAlg.ext (metric_gram_isAlgCurvForm g x K) _ u v w z
  intro a b
  rw [hAlg.anti_last a b a b, hsec a b, g.symm x b a]
  ring

omit [T2Space M] in
theorem metricRm04At_vec4_nonneg_of_constant_nonnegative_curvature
    (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ} (hc : 0 ≤ c)
    (hcurv : ∀ v w : TangentSpace I x,
      metricRm04At g x (vec4 v w w v) =
        c * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2))
    (v w : TangentSpace I x) :
    0 ≤ metricRm04At g x (vec4 v w w v) := by
  rw [hcurv v w]
  refine mul_nonneg hc ?_
  have hcs := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x v w
  have hv : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  have hw : 0 ≤ g.inner x w w := metric_inner_self_nonneg g x w
  have h1 : -(Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) ≤
      |g.inner x v w| := by
    have hnn : 0 ≤ Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith [abs_nonneg (g.inner x v w)]
  have hsq : (g.inner x v w) ^ 2 ≤
      (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' h1 hcs
  rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hw] at hsq
  linarith

variable [BoundarylessManifold I M]

theorem riemannOp_eq_of_constant_sectional_numerator
    (g : SmoothRiemannianMetric I M) (x : M) (K : ℝ)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u =
        K * (g.inner x u u * g.inner x v v - g.inner x u v ^ 2))
    (u v w : TangentSpace I x) :
    riemannOp (leviCivitaConnection g) x u v w =
      K • (g.inner x v w • u - g.inner x u w • v) := by
  apply LeviCivita.Koszul.eq_of_inner_eq g
  intro z
  rw [g.symm x (riemannOp (leviCivitaConnection (I := I) g) x u v w) z,
    ← metricRm04StandardAt_eq_inner_riemannOp,
    metricRm04StandardAt_eq_of_constant_sectional_numerator g x K hsec]
  simp only [map_smul, smul_apply, map_sub, sub_apply, smul_eq_mul]
  ring

theorem sqrt_inner_riemannOp_self_eq_abs_of_constant_sectional_numerator
    (g : SmoothRiemannianMetric I M) (x : M) (K : ℝ)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u =
        K * (g.inner x u u * g.inner x v v - g.inner x u v ^ 2))
    (u v : TangentSpace I x) (hu : g.inner x u u = 1)
    (hv : g.inner x v v = 1) (huv : g.inner x u v = 0) :
    Real.sqrt (g.inner x (riemannOp (leviCivitaConnection g) x u v v)
      (riemannOp (leviCivitaConnection g) x u v v)) = |K| := by
  rw [riemannOp_eq_of_constant_sectional_numerator g x K hsec,
    hv, huv, one_smul, zero_smul, sub_zero,
    DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_smul, hu,
    Real.sqrt_one, mul_one]

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature


variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem secLower_nonneg_of_constant_nonnegative_curvature
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {c : ℝ} (hc : 0 ≤ c)
    (hcurv : ∀ (z : M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04At g z (vec4 v w w v) =
        c * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2)) :
    SecLower g 0 (Set.univ : Set M) := by
  intro y _ v w
  rw [zero_mul]
  exact metricRm04At_vec4_nonneg_of_constant_nonnegative_curvature g y hc (hcurv y) v w

omit [T2Space M] [SigmaCompactSpace M] in
theorem secLower_zero_of_constantCurvature (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hcurv : ∀ (z : M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2)) :
    SecLower g 0 (Set.univ : Set M) :=
  secLower_nonneg_of_constant_nonnegative_curvature g (c := 1 / 6) (by norm_num) hcurv

omit [SigmaCompactSpace M] in
theorem curvatureOperatorLowerBoundAt_of_constantCurvature
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hcurv : ∀ (z : M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2))
    (y : M) :
    curvatureOperatorLowerBoundAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g y) 0 := by
  have h := (DimensionThree.secLower_iff_curvatureOperatorLowerBoundAt (M := M) g
    (by simp [ThreeSpace]) 0 Set.univ).mp
      (secLower_zero_of_constantCurvature g hcurv)
  simpa using h y trivial

end DifferentialGeometry.Geometry.Curvature
