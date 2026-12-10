module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.TangentialGradientPinning
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RankOneValueCoordinates

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_pinned_edge_tangential_coordinate (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {Y : Type*} [MetricSpace Y] (p : M) (y₀ : Y)
    {ι μ : ℝ} (hι : 0 < ι) (hμ : 0 < μ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ Δ : ℝ, 1 ≤ Δ → ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
      ∀ α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) b,
      (∀ z ∈ Metric.ball p b⁻¹, Comparison.SectionalBoundedBelowAt g z (-b ^ 2)) →
      ∃ f : M → ℝ, ∃ O : Set M, IsOpen O ∧ Metric.closedBall p (100 * Δ) ⊆ O ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f O ∧ f p = 0 ∧
        (∀ x ∈ Metric.ball p (100 * Δ), |f x - (α.toFun x).fst| < μ * Δ) ∧
        ∀ y ∈ Metric.ball p (16 * Δ), ∀ a : M, Δ / 80 ≤ dist y a → dist y a ≤ 40 * Δ →
          (1 - θ) * dist y a ≤ (α.toFun a).fst - (α.toFun y).fst →
          ∀ v : TangentSpace I y, g.inner y v v = 1 →
          intrinsicGeodesic g hEnorm y v (dist y a) = a →
          ∀ X : TangentSpace I y,
            |mvfderiv (I := I) f y X - g.inner y v X| ≤ ι * Real.sqrt (g.inner y X X) := by
  obtain ⟨σ₀, hσ₀hpin⟩ := exists_tangential_gradient_pinning hι
  let σ : ℝ := min σ₀ (1 / 2)
  have hσs : 0 < σ ∧ σ ≤ σ₀ ∧ σ < 1 :=
    ⟨lt_min hσ₀hpin.1 one_half_pos, min_le_left _ _, (min_le_right _ _).trans_lt one_half_lt_one⟩
  refine ⟨σ₀, hσ₀hpin.1, fun Δ hΔ => ?_⟩
  obtain ⟨β₀, hβ₀hcoord⟩ := Comparison.exists_rankOne_coordinate_value_tolerance
    (by linarith : (0 : ℝ) < 100 * Δ) (by linarith : 2 * (100 * Δ) < 1000 * Δ)
    (by positivity : 0 < μ * Δ) hσs.1 hσs.2.2
  obtain ⟨b₁, hb₁hpin⟩ := hσ₀hpin.2 Δ (zero_lt_one.trans_le hΔ)
  refine ⟨min β₀ b₁, lt_min hβ₀hcoord.1 hb₁hpin.1, fun b hb hbsmall α hsec => ?_⟩
  obtain ⟨f, O, hO, hCO, hf, hfp, hfl, hvalue, -, -, htest⟩ :=
    hβ₀hcoord.2 b hb (hbsmall.trans_le (min_le_left _ _)) E H I M g hEnorm Y p y₀ α hsec
  exact ⟨f, O, hO, hCO, hf, hfp, hvalue,
    fun y hy a ha1 ha2 hD v hv hva X =>
      let hyO : y ∈ O := hCO (mem_closedBall.mpr (by
        have : dist y p < 16 * Δ := hy
        linarith))
      let hfy : MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
        ((hf y hyO).contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt (by simp)
      hb₁hpin.2 σ σ₀ b (le_of_lt hσs.1) hσs.2.1 le_rfl hb (hbsmall.trans_le (min_le_right _ _))
        E H I M g hEnorm Y p y₀ α hsec f hfl htest y hy hfy a ha1
        ha2 hD v hv hva X⟩

end DifferentialGeometry.Geometry.Collapse
