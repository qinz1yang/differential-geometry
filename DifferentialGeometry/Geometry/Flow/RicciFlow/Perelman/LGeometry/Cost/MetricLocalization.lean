import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Localization
import DifferentialGeometry.Geometry.Metric.CurveEnergy.Minimizing
import DifferentialGeometry.Geometry.Metric.SolutionBasic

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle

section ComparisonCurve

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_contMDiff_curve_energy_eq_and_radius_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (C b r : ℝ) (hb : 0 < b) (hr : 0 < r)
    (x y : M) (hdist : riemannianEDistOf g x y ≤ ENNReal.ofReal (r / 4))
    (htime : 2 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C * b ^ 2 ≤ Real.log 2)
    (hsmall : 32 * b ^ 4 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C ≤ r ^ 2) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧ α 0 = x ∧ α b = y ∧
      curveEnergy g α 0 b = (riemannianEDistOf g x y).toReal ^ 2 / b ∧
      Real.sqrt b * Real.sqrt
        (Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C * b ^ 2) *
          (Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C * b ^ 2) *
            curveEnergy g α 0 b + 8 * b ^ 3 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C)) < r := by
  exact DifferentialGeometry.Geometry.Riemannian.exists_contMDiff_curve_energy_eq_and_radius_bound
    g hg C b r hb hr x y hdist htime hsmall

end ComparisonCurve

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {D : RealTimeInterval}

theorem exists_contMDiff_lCost_minimizer_in_ball_of_distance_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (C T b r : ℝ) (hb : 0 < b) (hr : 0 < r)
    (hreg : Icc (T - b ^ 2) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (S.base.metric t) z 4 (S.base.rm04 t z) ≤ C)
    (x y : M)
    (hdist : riemannianEDistOf (S.base.metric T) x y ≤ ENNReal.ofReal (r / 4))
    (htime : 2 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C * b ^ 2 ≤ Real.log 2)
    (hsmall : 32 * b ^ 4 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C ≤ r ^ 2) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧ α 0 = x ∧ α b = y ∧
      lLength S T (squareRootReparametrization α) 0 (b ^ 2) = lCost S T x y (b ^ 2) ∧
      ∀ s ∈ Icc 0 b, riemannianEDistOf (S.base.metric T) x (α s) < ENNReal.ofReal r := by
  obtain ⟨α₀, hα₀, h0, h1, _, hgap⟩ := exists_contMDiff_curve_energy_eq_and_radius_bound
    (S.base.metric T) (RiemannianMetricComplete.of_compact _) C b r hb hr x y hdist htime hsmall
  exact exists_contMDiff_lCost_minimizer_in_ball_of_curvature_bound S hS C T b r hb hreg hRm
    x y α₀ (hα₀.of_le (by simp)) h0 h1 hgap

end DifferentialGeometry.RicciFlow.Perelman
