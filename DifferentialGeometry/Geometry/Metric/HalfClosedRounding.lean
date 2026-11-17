module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRounding
public import DifferentialGeometry.Geometry.Metric.RoundingJets
public import DifferentialGeometry.Geometry.Metric.HalfClosedNorm
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Neck

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck.StandardCap

open DifferentialGeometry.RicciFlow.StandardCap
abbrev HalfClosedRounding.E3 := EuclideanSpace ℝ (Fin 3)
abbrev HalfClosedRounding.S2 := Metric.sphere (0 : HalfClosedRounding.E3) 1
abbrev HalfClosedRounding.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
abbrev HalfClosedRounding.cylinder := roundCylinderMetric (E := HalfClosedRounding.E3) (n := 2)
abbrev D (A : ℝ) := (univ : Set HalfClosedRounding.S2) ×ˢ Ioc (-A) 0
theorem factor_smooth : ContMDiff HalfClosedRounding.CylinderModel 𝓘(ℝ) ∞
    (fun q : HalfClosedRounding.S2 × ℝ => conformalFactor q.2) :=
  contDiff_conformalFactor.contMDiff.comp contMDiff_snd
theorem interior_subset (A : ℝ) : (roundingCollar A : Set (HalfClosedRounding.S2 × ℝ)) ⊆ D A :=
  fun _q hq => ⟨mem_univ _, hq.1, hq.2.le⟩

def roundingMetricOn {A : ℝ} (h : SmoothRiemannianMetricOn (I := HalfClosedRounding.CylinderModel) (D A)) :
    SmoothRiemannianMetricOn (I := HalfClosedRounding.CylinderModel) (D A) :=
  h.conformal (fun q : HalfClosedRounding.S2 × ℝ => conformalFactor q.2) factor_smooth.contMDiffOn

@[simp] theorem roundingMetricOn_inner {A : ℝ}
    (h : SmoothRiemannianMetricOn (I := HalfClosedRounding.CylinderModel) (D A)) (q : HalfClosedRounding.S2 × ℝ)
    (v w : TangentSpace HalfClosedRounding.CylinderModel q) :
    (roundingMetricOn h).inner q v w = Real.exp (2 * conformalFactor q.2) * h.inner q v w := rfl

theorem roundingMetricOn_restrictOpen {A : ℝ}
    (h : SmoothRiemannianMetricOn (I := HalfClosedRounding.CylinderModel) (D A)) :
    (roundingMetricOn h).restrictOpen (roundingCollar A) (interior_subset A) =
      roundingMetric A (h.restrictOpen (roundingCollar A) (interior_subset A)) := by
  exact h.conformal_restrictOpen (fun q : HalfClosedRounding.S2 × ℝ => conformalFactor q.2)
    factor_smooth.contMDiffOn (roundingCollar A) (interior_subset A)

theorem halfClosedCovDeriv_roundingMetricOn_eq_at_height_zero {A : ℝ}
    (h : SmoothRiemannianMetricOn (I := HalfClosedRounding.CylinderModel) (D A))
    (gRef : SmoothRiemannianMetric HalfClosedRounding.CylinderModel (HalfClosedRounding.S2 × ℝ))
    (q : HalfClosedRounding.S2 × ℝ) (hq : q ∈ D A) (hz : q.2 = 0) (m : ℕ) :
    (roundingMetricOn h).halfClosedCovDeriv gRef m q hq =
      h.halfClosedCovDeriv gRef m q hq := by
  obtain ⟨U, hqU, _, k, hk⟩ :=
    exists_local_metric_extension_of_halfClosed_cylinder_section
      (S := HalfClosedRounding.S2) (I := 𝓡 2) (A := A)
      h.inner h.contMDiffOn h.symm h.pos q hq
  let F : U → ℝ := fun y => conformalFactor (y : HalfClosedRounding.S2 × ℝ).2
  have hF : ContMDiff HalfClosedRounding.CylinderModel 𝓘(ℝ) ∞ F :=
    contDiff_conformalFactor.contMDiff.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (I := HalfClosedRounding.CylinderModel) (U := U)))
  let kt := conformalMetricOfContDiff k F hF
  exact ((roundingMetricOn h).halfClosedCovDeriv_eq_local gRef U kt
      (fun y hy v w => (conformalMetricOfContDiff_inner k F hF y v w).trans
        ((congrArg (fun a : ℝ => Real.exp (2 * F y) * a) (hk y hy v w)).trans
          (roundingMetricOn_inner h (y : HalfClosedRounding.S2 × ℝ) v w).symm))
      m q hq hqU).trans
    ((metricCovDeriv_conformalFactor_eq_at_height_zero U k (gRef.restrictOpen U)
        ⟨q, hqU⟩ hz m).trans
      (h.halfClosedCovDeriv_eq_local gRef U k hk m q hq hqU).symm)

theorem halfClosedDerivENormSup_eq_roundingCollar {A : ℝ}
    (h : SmoothRiemannianMetricOn (I := HalfClosedRounding.CylinderModel) (D A)) (p : ℕ) :
    h.halfClosedDerivENormSup HalfClosedRounding.cylinder HalfClosedRounding.cylinder p =
      metricDerivENormSupOn univ p
        (h.restrictOpen (roundingCollar A) (interior_subset A))
        (roundingReference A) (roundingReference A) := by
  apply h.halfClosedDerivENormSup_eq_interior HalfClosedRounding.cylinder HalfClosedRounding.cylinder p (roundingCollar A)
  ext q
  change q.2 ∈ Ioo (-A) 0 ↔ q.1 ∈ (univ : Set HalfClosedRounding.S2) ∧ q.2 ∈ Ioo (-A) 0
  simp only [mem_univ, true_and]

theorem exists_conformal_rounding :
    ∃ εrd crd A : ℝ, 0 < εrd ∧ 0 < crd ∧ 0 < A ∧ 2 * A < 1 / 2 ∧
      (∀ q : HalfClosedRounding.S2 × ℝ, q.2 ∈ Ico (-2 * A) 0 → ∀ u v : HalfClosedRounding.E3,
        metric.inner (conformalChart q : HalfClosedRounding.E3) u u *
          metric.inner (conformalChart q : HalfClosedRounding.E3) v v -
          (metric.inner (conformalChart q : HalfClosedRounding.E3) u v) ^ 2 ≠ 0 →
        0 < sectionalCurvature metric (conformalChart q : HalfClosedRounding.E3) u v) ∧
      (∀ z ∈ Ioo (-A) 0,
        conformalFactor z < 0 ∧ 0 < deriv conformalFactor z ∧
          deriv (deriv conformalFactor) z < 0 ∧
          max |conformalFactor z| |deriv conformalFactor z| ≤
            εrd * (-deriv (deriv conformalFactor) z)) ∧
      intervalDerivativeNorm contDiff_conformalFactor 2 (-A) 0 < εrd ∧
      ∀ h : SmoothRiemannianMetricOn (I := HalfClosedRounding.CylinderModel) (D A),
        h.halfClosedDerivENormSup HalfClosedRounding.cylinder HalfClosedRounding.cylinder 2 < ENNReal.ofReal εrd →
        let g := h.restrictOpen (roundingCollar A) (interior_subset A)
        let gRound := (roundingMetricOn h).restrictOpen (roundingCollar A) (interior_subset A)
        (∀ x : roundingCollar A,
          metricScalarAt g x + crd * (-deriv (deriv conformalFactor) (x : HalfClosedRounding.S2 × ℝ).2) ≤
              metricScalarAt gRound x ∧
            2 * leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x) +
                crd * (-deriv (deriv conformalFactor) (x : HalfClosedRounding.S2 × ℝ).2) ≤
              2 * leastCurvatureOperatorEigenvalueAt gRound x
                (metricAlgebraicCurvatureTensorAt gRound x)) ∧
          ∀ (gRef : SmoothRiemannianMetric HalfClosedRounding.CylinderModel (HalfClosedRounding.S2 × ℝ))
            (q : HalfClosedRounding.S2 × ℝ) (hq : q ∈ D A), q.2 = 0 → ∀ m : ℕ,
            (roundingMetricOn h).halfClosedCovDeriv gRef m q hq =
              h.halfClosedCovDeriv gRef m q hq := by
  obtain ⟨A, hA, hAsmall, hplanes, hprofile, hnorm, hgain⟩ :=
    exists_curvature_rounding_collar (η := (1 / 100000000 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨1 / 100000000, 1 / 2, A, by norm_num, by norm_num,
    hA, hAsmall, hplanes, hprofile, hnorm, ?_⟩
  intro h hclose
  have hi : metricDerivENormSupOn univ 2
      (h.restrictOpen (roundingCollar A) (interior_subset A))
      (roundingReference A) (roundingReference A) < ENNReal.ofReal (1 / 100000000 : ℝ) := by
    rw [← halfClosedDerivENormSup_eq_roundingCollar h 2]
    exact hclose
  constructor
  · intro x
    rw [roundingMetricOn_restrictOpen, one_div_mul_eq_div]
    exact hgain (h.restrictOpen (roundingCollar A) (interior_subset A)) hi x
  · intro gRef q hq hz m
    exact halfClosedCovDeriv_roundingMetricOn_eq_at_height_zero h gRef q hq hz m

end DifferentialGeometry.Geometry.Neck.StandardCap
