module

public import DifferentialGeometry.Geometry.Comparison.AnnularDirections
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RankOneAdaptedCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Real Bundle Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe uE uH uR v

theorem exists_simultaneous_rankOne_minimizing_tests {γ : ℝ}
    (hγ : 0 < γ) (hγone : γ < 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ < min γ (1 / 4) ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uR) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
        (Y : Type v) [MetricSpace Y] (q : M) (y₀ : Y)
        (α : KleinerLottApprox q (WithLp.toLp 2 ((0 : ℝ), y₀)) ν),
        (∀ y ∈ Metric.ball q ν⁻¹, SectionalBoundedBelowAt g y (-ν ^ 2)) →
        ∃ φ : M → ℝ,
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ (Metric.ball q 1) ∧ φ q = 0 ∧
          (∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
            |φ x - φ y| ≤ (1 + γ) * dist x y) ∧
          (∀ x ∈ Metric.ball q 1, Metric.infDist (φ x) (Ioo (-1 : ℝ) 1) ≤ γ) ∧
          (∀ t ∈ Ioo (-1 : ℝ) 1,
            Metric.infDist t (φ '' Metric.ball q 1) ≤ γ) ∧
          (∀ x ∈ Metric.ball q 1, ∀ z ∈ Metric.ball q γ⁻¹, 1 < dist x z →
            ∀ w : TangentSpace I x, g.inner x w w = 1 →
            intrinsicGeodesic g hEnorm x w (dist x z) = z →
            |mvfderiv (I := I) φ x w -
              ((α.toFun z).fst - (α.toFun x).fst) / dist x z| < γ) ∧
          ∀ x ∈ Metric.ball q 1, ∀ z ∈ Metric.ball q γ⁻¹, 1 < dist x z →
            (∀ w ∈ minimizingDirectionsTo g hEnorm {z} x,
              |mvfderiv (I := I) φ x w -
                ((α.toFun z).fst - (α.toFun x).fst) / dist x z| < γ) ∧
            ∀ w ∈ minimizingDirectionsTo g hEnorm {z} x,
              ∀ w' ∈ minimizingDirectionsTo g hEnorm {z} x,
                |mvfderiv (I := I) φ x w - mvfderiv (I := I) φ x w'| < 2 * γ := by
  obtain ⟨ν₀, hν₀, hν₀bound, hproduction⟩ :=
    Comparison.exists_rankOne_adapted_coordinate_parameters.{uE, uH, uR, v} hγ hγone
  refine ⟨ν₀, hν₀, hν₀bound, ?_⟩
  intro ν hν hνsmall E instNorm instSpace instFinite instNe H instTop I instBoundary
    M instMetric instChart instManifold instSigma instComplete instRB instRiem instContinuous
    g hEnorm Y instY q y₀ α hsec
  obtain ⟨φ, hsm, hq, hlip, himage, hcover, htest⟩ :=
    hproduction ν hν hνsmall E H I M g hEnorm Y q y₀ α hsec
  refine ⟨φ, hsm, hq, hlip, himage, hcover, htest, ?_⟩
  intro x hx z hz hxz
  have hall (w : TangentSpace I x) (hw : w ∈ minimizingDirectionsTo g hEnorm {z} x) :
      |mvfderiv (I := I) φ x w -
        ((α.toFun z).fst - (α.toFun x).fst) / dist x z| < γ := by
    exact htest x hx z hz hxz w hw.1
      (by simpa only [Metric.infDist_singleton, mem_singleton_iff] using hw.2)
  refine ⟨hall, ?_⟩
  intro w hw w' hw'
  have h1 := abs_lt.mp (hall w hw)
  have h2 := abs_lt.mp (hall w' hw')
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end DifferentialGeometry.Geometry.Comparison
