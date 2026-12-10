module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolutionRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FixedDepthEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarGeodesic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.SegmentScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardParabolicConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardTerminalRay
public import DifferentialGeometry.Geometry.Metric.CurveScaling
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompleteLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.UniformLifetime
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction

public section

noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLowerComparison.E3 := EuclideanSpace ℝ (Fin 3)
private local instance (U : TopologicalSpace.Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLowerComparison.E3) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)

theorem exists_uniform_standard_metric_two_jet_reference_bound
    (T : ℝ) (hT : 0 ≤ T) (hT1 : T < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Q : StandardSolution) (U : TopologicalSpace.Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLowerComparison.E3),
      ∀ t ∈ Icc 0 T, ∀ (G : SmoothRiemannianMetric (𝓡 3) U) (x : U) (q : ℕ), q ≤ 2 →
        metricDerivNorm q G ((Q.val.metric t).restrictOpen U)
          ((Q.val.metric t).restrictOpen U) x ≤
          D * ∑ j ∈ Finset.range 3, metricDerivNorm j G ((Q.val.metric t).restrictOpen U)
            (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) x := by
  obtain ⟨D, hD, hbound⟩ := exists_uniform_standard_metric_deriv_norm_reference_bound T hT hT1 2
  refine ⟨D, hD, ?_⟩
  intro Q U t ht G x q hq
  exact hbound U Q t ht G ((Q.val.metric t).restrictOpen U) q hq x

theorem exists_uniform_standard_metric_scalar_lower_comparison
    (T : ℝ) (hT : 0 ≤ T) (hT1 : T < 1) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ (Q : StandardSolution) (U : TopologicalSpace.Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLowerComparison.E3)
      (G : SmoothRiemannianMetric (𝓡 3) U), ∀ t ∈ Icc 0 T, ∀ x : U,
      (∀ j : ℕ, j ≤ 2 → metricDerivNorm j G ((Q.val.metric t).restrictOpen U)
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) x ≤ eta) →
      (∀ v : TangentSpace (𝓡 3) x,
        (1 / 2) * ((Q.val.metric t).restrictOpen U).inner x v v ≤ G.inner x v v) ∧
      (1 / 2) * metricScalarAt ((Q.val.metric t).restrictOpen U) x ≤ metricScalarAt G x := by
  have hTl : ENNReal.ofReal T < uniformStandardLifetime := by
    rw [uniformStandardLifetime_eq_one]
    exact ENNReal.ofReal_lt_one.mpr hT1
  obtain ⟨_, K, hK, hRm⟩ := uniformStandardLifetime_slab T hT hTl
  obtain ⟨D, hD, hreference⟩ := exists_uniform_standard_metric_two_jet_reference_bound T hT hT1
  obtain ⟨c, hc, hscalar⟩ := exists_standard_scalar_lower_bound
  let B := 9 * (864 + 18 * K)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let delta := min (1 / 6) (c / (2 * (B + 1)))
  have hdelta : 0 < delta := lt_min (by norm_num) (by positivity)
  have hd6 : delta ≤ 1 / 6 := min_le_left _ _
  have hdB : B * delta ≤ c / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (B + 1))).mp
      (min_le_right (1 / 6) (c / (2 * (B + 1))))
    change delta * (2 * (B + 1)) ≤ c at hh
    nlinarith
  let eta := delta / (3 * (D + 1))
  have heta : 0 < eta := by dsimp only [eta]; positivity
  have hDeta : D * (3 * eta) ≤ delta := by
    have hid : eta * (3 * (D + 1)) = delta := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨eta, heta, ?_⟩
  intro Q U G t ht x hjets
  let g := (Q.val.metric t).restrictOpen U
  have hjet : ∀ j : ℕ, j ≤ 2 → metricDerivNorm j G g g x ≤ delta := by
    intro j hj
    have hsum : (∑ k ∈ Finset.range 3, metricDerivNorm k G g
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) x) ≤ 3 * eta := by
      calc
        _ ≤ ∑ _k ∈ Finset.range 3, eta := Finset.sum_le_sum fun k hk =>
          hjets k (by have := Finset.mem_range.mp hk; omega)
        _ = 3 * eta := by simp
    exact (hreference Q U t ht G x j hj).trans
      ((mul_le_mul_of_nonneg_left hsum hD).trans hDeta)
  have hric : ∀ v : TangentSpace (𝓡 3) x,
      |ricciTensor g x v v| ≤ (9 * K) * g.inner x v v := by
    intro v
    have hh := DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound
      Q.val.toSolutionOn x.val v (Real.sqrt_le_iff.mp (hRm Q t ht x.val)).2
    simpa only [g, DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply,
      PartialStandardSolution.toSolutionOn_metric, finrank_euclideanSpace, Fintype.card_fin,
      Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num, Real.sqrt_sq hK] using hh
  have hdiff := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.metricScalar_difference_le_relative_two_jets g G x hdelta.le
    (by linarith : delta ≤ 1) (by simpa using (show (3 : ℝ) * delta ≤ 1 / 2 by linarith))
    hjet hric
  have hdiff' : |metricScalarAt G x - metricScalarAt g x| ≤ B * delta := by
    simpa only [B, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
      show (3 : ℝ) ^ 2 = 9 by norm_num, show (2 : ℝ) * (9 * K) = 18 * K by ring] using hdiff
  have hsc : c ≤ metricScalarAt g x := by
    have ht1 : t < 1 := ht.2.trans_lt hT1
    have hcle : c ≤ c / (1 - t) := by
      apply (le_div_iff₀ (by linarith : 0 < 1 - t)).mpr
      nlinarith [mul_nonneg hc.le ht.1]
    exact hcle.trans (by
      simpa only [g, RicciRestriction.metricScalarAt_restrictOpen] using hscalar Q x.val t ⟨ht.1, ht1⟩)
  constructor
  · intro v
    have hb := DifferentialGeometry.Geometry.Metric.inner_bounds_of_metricDerivNorm_le
      g G x (hjet 0 (by norm_num)) v
    have hn := metric_inner_self_nonneg g x v
    have hsmall := mul_le_mul_of_nonneg_right (by linarith : delta ≤ 1 / 2) hn
    linarith [hb.1]
  · have hlow := (abs_le.mp hdiff').1
    nlinarith

end DifferentialGeometry.RicciFlow
