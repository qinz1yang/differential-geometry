module

public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DihedralMetric
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff
open scoped EuclideanSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] DifferentialGeometry.Geometry.Collapse.sphereCompact

namespace DifferentialGeometry.Geometry.Collapse

universe u

private theorem dihedralThinCylinderMetric_sectional_nonneg
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (x : sphereCylinder) :
    SectionalBoundedBelowAt (dihedralThinCylinderMetric ε L hε hL) x 0 := by
  let c : ℝ := 2 * L / ε
  have hc : 0 < c := div_pos (mul_pos (by norm_num) hL) hε
  let Φ := (Diffeomorph.refl ((𝓡 2))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne').toContinuousLinearEquiv.toDiffeomorph
  have hcancel : c * ε = 2 * L := div_mul_cancel₀ _ hε.ne'
  have hscale : ε ^ 2 * c ^ 2 = (2 * L) ^ 2 := by
    rw [← mul_pow, mul_comm ε c, hcancel]
  have hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (scaleMetric (ε ^ 2) (pow_pos hε 2) slimSphereMetric) Φ =
      dihedralThinCylinderMetric ε L hε hL := by
    rw [DifferentialGeometry.Geometry.Metric.Diffeomorph.pullbackMetricCross_scaleMetric]
    change scaleMetric (ε ^ 2) (pow_pos hε 2)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).prod
          (DifferentialGeometry.euclideanMetric (E := ℝ))) Φ) = _
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    dsimp only [Φ]
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_prod_euclidean_smul]
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    dsimp only [dihedralThinCylinderMetric]
    rw [scaleMetric_inner, SmoothRiemannianMetric.prod_inner,
      SmoothRiemannianMetric.prod_inner]
    dsimp only [scaleMetric]
    change ε ^ 2 *
      ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 v.1 w.1 +
        c ^ 2 * (DifferentialGeometry.euclideanMetric (E := ℝ)).inner y.2 v.2 w.2) =
      ε ^ 2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 v.1 w.1 +
        (2 * L) ^ 2 * (DifferentialGeometry.euclideanMetric (E := ℝ)).inner y.2 v.2 w.2
    rw [mul_add, ← mul_assoc, hscale]
  have hnonneg : SectionalBoundedBelowAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (scaleMetric (ε ^ 2) (pow_pos hε 2) slimSphereMetric) Φ) x 0 :=
    Curvature.Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross _ Φ x
      ((SectionalBoundedBelowAt.scaleMetric_iff (pow_pos hε 2)).mpr
        (by simpa only [zero_mul] using slimSphereMetric_sectional_nonneg (Φ x)))
  exact hmetric ▸ hnonneg

theorem dihedralMetric_sectional_nonneg (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (x : (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) :
    SectionalBoundedBelowAt (dihedralMetric ε L hε hL) x 0 := by
  obtain ⟨z, rfl⟩ := dihedralProjection_surjective x
  have hs : SectionalBoundedBelowAt (dihedralRechartedMetric ε L hε hL) z 0 :=
    Curvature.Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross _ _ z
      (dihedralThinCylinderMetric_sectional_nonneg ε L hε hL _)
  rw [← dihedralMetric_pullback] at hs
  intro v w
  let D := dihedralProjection_localDiffeomorph.mfderivToContinuousLinearEquiv
    (by decide) z
  have hv : mfderiv (𝓡 3) (𝓡 3) dihedralProjection z (D.symm v) = v :=
    D.apply_symm_apply v
  have hw : mfderiv (𝓡 3) (𝓡 3) dihedralProjection z (D.symm w) = w :=
    D.apply_symm_apply w
  have h := hs (D.symm v) (D.symm w)
  simp only [zero_mul] at h ⊢
  rw [Curvature.metricRm04StandardAt_localPullMetric, hv, hw] at h
  exact h

theorem exists_dihedralCurvatureDerivative_bound (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℝ) (hL : 0 < L), ∀ k ≤ K,
    ∀ x : (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier,
      Curvature.CurvatureOperator.Derivatives.curvDerivNorm k (dihedralMetric ε L hε hL) x ≤ A := by
  let gS := scaleMetric (ε ^ 2) (pow_pos hε 2)
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  obtain ⟨B, hB⟩ := Compactness.CheegerGromov.Finite.exists_curvDerivNorm_bound_of_isCompact
    gS K (C := Set.univ) isCompact_univ
  refine ⟨max B 1, lt_of_lt_of_le (by norm_num) (le_max_right B 1), ?_⟩
  intro L hL k hk x
  obtain ⟨z, rfl⟩ := dihedralProjection_surjective x
  have hquot := Curvature.CurvatureOperator.Derivatives.curvDerivNorm_localPullMetric
    (dihedralMetric ε L hε hL) dihedralProjection dihedralProjection_localDiffeomorph k z
  rw [dihedralMetric_pullback] at hquot
  rw [← hquot, dihedralRechartedMetric,
    DifferentialGeometry.Geometry.Curvature.curvatureDerivativeNorm_pullbackMetricCross]
  change Curvature.CurvatureOperator.Derivatives.curvDerivNorm k
    (gS.prod (scaleMetric ((2 * L) ^ 2) (pow_pos (mul_pos (by norm_num) hL) 2)
      (DifferentialGeometry.euclideanMetric (E := ℝ))))
    (sphereCylinderRechartDiffeomorph.symm z) ≤ max B 1
  rw [DifferentialGeometry.Geometry.Curvature.curvatureDerivativeNorm_prod_real]
  exact (hB k hk _ (Set.mem_univ _)).trans (le_max_left B 1)

end DifferentialGeometry.Geometry.Collapse
