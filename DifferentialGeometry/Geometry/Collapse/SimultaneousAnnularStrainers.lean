module

public import DifferentialGeometry.Geometry.Collapse.RiemannianOutwardPoint
public import DifferentialGeometry.Geometry.Comparison.AnnularStrainers
public import DifferentialGeometry.Geometry.Comparison.ModelSide
public import DifferentialGeometry.Geometry.Comparison.OutwardPrefixCalibration
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
public import DifferentialGeometry.Geometry.Metric.Approximation.AnnularExactStrainer
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Real Bundle Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u v

open DifferentialGeometry.MetricGeometry

theorem exists_simultaneous_original_annular_strainers {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      modelSideNegCurvature σ σ⁻¹ σ⁻¹ (Real.pi - σ) < 2 * σ⁻¹ * cos (θ / 2) ∧
      let δσ := min (1 / 600 : ℝ) (min (1 / 60) ((1 - cos θ) / 600))
      let Λσ := max (20 * σ⁻¹) (max ((1 / 60) / sqrt σ) 2)
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)]
        [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M), IsMetricNorm g → ∀ p : M,
      (∀ y ∈ ball p 400, SectionalBoundedBelowAt g y (-((1 / 60) ^ 2))) →
      ∀ (C : Type v) [MetricSpace C] (o : C), RadialConeData o →
      ∀ {δ : ℝ}, KleinerLottApprox p o δ → δ < δσ →
      ∀ q : M, 1 / 10 ≤ dist p q → dist p q ≤ 10 →
      ∃ z : M, dist q z = dist p q ∧ 2 * dist p q - dist p z < 15 * δ ∧
        Real.pi - θ < comparisonAngleNegCurvature ((1 / 60) ^ 2)
          (dist q p) (dist q z) (dist p z) ∧
        (∀ x : M, 0 < dist q x → dist q x + dist x z = dist q z →
          0 ≤ dist q p + dist q x - dist p x ∧
          dist q p + dist q x - dist p x < 2 * dist q x * (1 - cos θ) ∧
          ∀ μ : ℝ, 0 < μ → μ * dist q x - 2 * (μ * dist q x) * (1 - cos θ) <
            μ * dist p x - μ * dist p q ∧
            μ * dist p x - μ * dist p q ≤ μ * dist q x) ∧
        ∀ lam : ℝ, Λσ ≤ lam → ∃ hlam : 0 < lam,
          (∀ y ∈ riemannianBallOf (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) q σ⁻¹,
            SectionalBoundedBelowAt (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) y (-σ)) ∧
          ∃ a b : M,
          dist q a = σ⁻¹ / lam ∧ dist q b = σ⁻¹ / lam ∧
          dist q a + dist a p = dist q p ∧ dist q b + dist b z = dist q z ∧
          Real.pi - σ < comparisonAngleNegCurvature σ (lam * dist q a) (lam * dist q b)
            (lam * dist a b)
 := by
  obtain ⟨θ, hθ, hθone, hside, hkernel⟩ :=
    exists_annular_strainer_constants.{u, v} hσ hσone
  refine ⟨θ, hθ, hθone, hside, ?_⟩
  dsimp only at hkernel ⊢
  intro M mM cM sM scM cmM rM rmM crM g hEnorm p hsec C mC o H δ φ hδ q hq1 hq2
  have hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
    intro a b
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_dist]
  have hcomp : fourPointComparison ((1 / 60) ^ 2) (ball p 21) := by
    apply fourPointComparison_of_sectional_lower_bound_on_eight_ball g hmetric p (by positivity)
    intro y hy
    exact hsec y (_root_.Metric.ball_subset_ball (by norm_num) hy)
  obtain ⟨z, hz, he, ha, hpref, hanchors⟩ :=
    hkernel M C (exists_riemannian_metric_segment g hEnorm) p o H φ hδ hcomp q hq1 hq2
  refine ⟨z, hz, he, ha, hpref, ?_⟩
  intro lam hΛ
  have hL : σ⁻¹ ≤ lam := by
    have h := (le_max_left _ _).trans hΛ
    have hi : 0 < σ⁻¹ := inv_pos.mpr hσ
    linarith
  have hlam : 0 < lam := (inv_pos.mpr hσ).trans_le hL
  refine ⟨hlam, ?_, hanchors lam hΛ⟩
  intro y hy
  have hσlam : 1 ≤ σ * lam := by
    have h := mul_le_mul_of_nonneg_left hL hσ.le
    rwa [mul_inv_cancel₀ hσ.ne'] at h
  have hy' : y ∈ riemannianBallOf g q (σ⁻¹ / lam) := by
    have h := riemannianBallOf_scaleMetric (lam ^ 2) (pow_pos hlam 2) g q (σ⁻¹ / lam)
    rw [Real.sqrt_sq hlam.le, show lam * (σ⁻¹ / lam) = σ⁻¹ by field_simp] at h
    rwa [h] at hy
  have hs1 : σ⁻¹ / lam ≤ 1 := by
    rw [div_le_one hlam]
    exact hL
  have hyp : y ∈ ball p 400 := by
    rw [DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm
      g hEnorm] at hy'
    have h1 : dist y q < σ⁻¹ / lam := hy'
    change dist y p < 400
    linarith [dist_triangle y q p, dist_comm q p]
  have h := DifferentialGeometry.RicciFlow.sectionalBoundedBelowAt_scaleMetric
    ((hsec y hyp).mono (show -(σ * lam ^ 2) ≤ -((1 / 60) ^ 2) by nlinarith))
    (lam ^ 2) (pow_pos hlam 2)
  rwa [show -(σ * lam ^ 2) / lam ^ 2 = -σ by field_simp] at h

end DifferentialGeometry.Geometry.Collapse
