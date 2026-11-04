module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Collapse.EdgeFullCollarFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChartApplications
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe uE uH u v

theorem exists_slimChart_vs {Δ σ vs : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 100)
    (hvs : 0 < vs) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
        (Y : Type v) [MetricSpace Y] (p : M) (y₀ : Y)
        (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) →
        (∀ y ∈ Metric.ball p β⁻¹, SectionalBoundedBelowAt g y (-β ^ 2)) →
        ∃ c : SlimChart g hEnorm Δ σ α,
          ∀ x ∈ Metric.ball p (10 ^ 6 * Δ), |c.coord x - (α.toFun x).fst| < vs := by
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨β₁, hβ₁, h19⟩ := exists_rankOne_coordinate_value_tolerance
    (L := 10 ^ 6 * Δ) (T := 10 ^ 6 * Δ / σ) (e := min vs (Δ / 100)) (σ := σ) (by positivity)
    (by rw [lt_div_iff₀ hσ]; nlinarith) (lt_min hvs (by positivity)) hσ (by linarith)
  refine ⟨min β₁ (1 / (10 ^ 8 * Δ)), lt_min hβ₁ (by positivity), ?_⟩
  intro β hβ hβ₀ E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ _ g hEnorm Y _ p y₀ α hD hsec
  have hβΔ : β * (10 ^ 8 * Δ) ≤ 1 := by
    have h := (hβ₀.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨η, O, hO, hLO, hη, hηp, hηl, hval, -, -, htest⟩ :=
    h19 β hβ (hβ₀.trans_le (min_le_left _ _)) E H I M g hEnorm Y p y₀ α hsec
  exact ⟨SlimChart.ofCoordinate g hEnorm hΔ hσ hσ1 hβΔ α hD η O hO hLO hη hηp hηl
    (fun x hx => (hval x hx).trans_le (min_le_right _ _)) htest,
    fun x hx => (hval x hx).trans_le (min_le_left _ _)⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_slimChart_at_centre_vs {Δ σs vs : ℝ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs)
    (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
    ∀ (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
      (g : SmoothRiemannianMetric I M)
      (hmetric : ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b))
      (R : ℝ) (hR : 0 < R) (p : M) (A : Type v) [MetricSpace A] (a : A),
      (∀ y z : A, dist y z ≤ 10 ^ 3 * Δ) →
      ∀ α : @KleinerLottApprox M (WithLp 2 (ℝ × A)) (m.rescale R⁻¹ (inv_pos.mpr hR)) _ p
        (WithLp.toLp 2 ((0 : ℝ), a)) β,
      (∀ z ∈ ball p (β⁻¹ * R), SectionalBoundedBelowAt g z (-(β / R) ^ 2)) →
      let hMc : CompleteSpace M := complete_of_compact
      letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold I M :=
        radialScaledManifold (m := m) g hmetric R⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace M := (m.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let gR : SmoothRiemannianMetric I M := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      have hnR : IsMetricNorm (I := I) (M := M) gR := isMetricNorm_of_riemannianBundle gR
      ∃ c : SlimChart gR hnR Δ σs α,
        ∀ x ∈ ball p (10 ^ 6 * Δ), |c.coord x - (α.toFun x).fst| < vs := by
  obtain ⟨β₀, hβ₀, h⟩ := exists_slimChart_vs.{uE, uH, u, v} hΔ hσs hσs1 hvs
  refine ⟨β₀, hβ₀, fun β hβ hββ₀ M m _ _ _ g hmetric R hR p A _ a hD α hsec => ?_⟩
  have hsecR := radialScaled_sectional_bound g (r := β⁻¹) hR hsec
  intro hMc
  let mR : MetricSpace M := m.rescale R⁻¹ (inv_pos.mpr hR)
  let bR := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
  let cR : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold I M :=
    radialScaledManifold (m := m) g hmetric R⁻¹ (inv_pos.mpr hR)
  let kR : CompleteSpace M := (m.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  intro gR hnR
  exact h β hβ hββ₀ E H I M gR hnR A p a α hD hsecR

attribute [local instance] nezero_finrank_euclideanThree_LC87

end DifferentialGeometry.Geometry.Collapse
