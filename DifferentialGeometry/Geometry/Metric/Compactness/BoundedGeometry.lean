module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Bounds
public import DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
public import DifferentialGeometry.Topology.Manifold.FiniteChartBalls

public section

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Metric.Compactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_chartGram_jet_bound_of_metricFamily
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ}
    (hJreg : J ⊆ D.regular) (hJc : IsCompact J)
    {ι : Type*} [Finite ι] (α : ι → M) (K : ι → Set E)
    (hK : ∀ i, IsCompact (K i)) (hKt : ∀ i, K i ⊆ interior (extChartAt I (α i)).target)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b i j t, t ∈ J → ∀ x ∈ K b,
      ‖iteratedFDeriv ℝ k (Coordinates.chartGramOnE (g t) (α b) i j) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := DifferentialGeometry.Analysis.exists_bound_spatial_iteratedFDeriv_on_compact
    (G := fun (b : ι × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) t x =>
      Coordinates.chartGramOnE (g t) (α b.1) b.2.1 b.2.2 x)
    (V := fun b => interior (extChartAt I (α b.1)).target) (K := fun b => K b.1)
    (fun _ => isOpen_interior) hJc (fun b => hK b.1) (fun b => hKt b.1)
    (fun b => Family.MetricFamilySmoothOn.chartGramOnE_contDiffOn hg hJreg (α b.1) b.2.1 b.2.2) k
    (by exact_mod_cast le_top)
  exact ⟨C, hC, fun b i j t ht x hx => hbound (b, i, j) t ht x hx⟩

theorem exists_chartChristoffel_jet_bound_of_metricFamily
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ}
    (hJreg : J ⊆ D.regular) (hJc : IsCompact J)
    {ι : Type*} [Finite ι] (α : ι → M) (K : ι → Set E)
    (hK : ∀ i, IsCompact (K i)) (hKt : ∀ i, K i ⊆ interior (extChartAt I (α i)).target)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b i j l t, t ∈ J → ∀ x ∈ K b,
      ‖iteratedFDeriv ℝ k (ChartBridge.Christoffel.chartChristoffel (g t) (α b) i j l) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := DifferentialGeometry.Analysis.exists_bound_spatial_iteratedFDeriv_on_compact
    (G := fun (b : ι × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E)) t x =>
      ChartBridge.Christoffel.chartChristoffel (g t) (α b.1) b.2.1 b.2.2.1 b.2.2.2 x)
    (V := fun b => interior (extChartAt I (α b.1)).target) (K := fun b => K b.1)
    (fun _ => isOpen_interior) hJc (fun b => hK b.1) (fun b => hKt b.1)
    (fun b => (Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn hg (fun x hx => hx)
      D.regular_isOpen.uniqueDiffOn (α b.1) b.2.1 b.2.2.1 b.2.2.2).mono
      (_root_.Set.prod_mono hJreg (subset_refl _))) k
    (by exact_mod_cast le_top)
  exact ⟨C, hC, fun b i j l t ht x hx => hbound (b, i, j, l) t ht x hx⟩

theorem exists_chartChristoffelContraction_bound_of_metricFamily
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ}
    (hJreg : J ⊆ D.regular) (hJc : IsCompact J)
    {ι : Type*} [Finite ι] (α : ι → M) (K : ι → Set E)
    (hK : ∀ i, IsCompact (K i)) (hKt : ∀ i, K i ⊆ interior (extChartAt I (α i)).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t, t ∈ J → ∀ x ∈ K b, ∀ u v : E,
      ‖chartChristoffelContraction (g t) (α b) u v x‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨B, hB, hb⟩ := exists_chartChristoffel_jet_bound_of_metricFamily hg hJreg hJc
    α K hK hKt 0
  let C := B * (∑ i, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖) ^ 2 *
    (∑ k, ‖chartModelBasis E k‖)
  have hC : 0 ≤ C := by positivity
  refine ⟨C + 1, by positivity, ?_⟩
  intro b t ht x hx u v
  have hb' (i j k) : ‖ChartBridge.Christoffel.chartChristoffel (g t) (α b) i j k x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using hb b i j k t ht x hx
  exact (norm_chartChristoffelContraction_le (g t) (α b) x u v hB.le hb').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : C ≤ C + 1) (norm_nonneg u)) (norm_nonneg v))

theorem exists_uniform_bounded_geometry_of_metricFamily
    [I.Boundaryless] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ}
    (hJreg : J ⊆ D.regular) (hJc : IsCompact J) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 1 ≤ C ∧ 0 ≤ B ∧
      ∃ S : Finset M, ∃ K : M → Set E,
        (∀ p ∈ S, IsCompact (K p) ∧ K p ⊆ (extChartAt I p).target) ∧
        (∀ q, ∃ p ∈ S, q ∈ (extChartAt I p).source ∧
          Metric.closedBall (extChartAt I p q) ρ ⊆ K p) ∧
        (∀ p ∈ S, ∀ t ∈ J, ∀ q ∈ (extChartAt I p).source,
          extChartAt I p q ∈ K p → ∀ v : TangentSpace I q,
            Real.sqrt ((g t).inner q v v) ≤ C *
              ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ q v‖ ∧
            ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ q v‖ ≤
              C * Real.sqrt ((g t).inner q v v)) ∧
        (∀ k : ℕ, ∃ Bk : ℝ, 0 < Bk ∧
          (∀ p ∈ S, ∀ i j t, t ∈ J → ∀ x ∈ K p,
            ‖iteratedFDeriv ℝ k (Coordinates.chartGramOnE (g t) p i j) x‖ ≤ Bk) ∧
          (∀ p ∈ S, ∀ i j l t, t ∈ J → ∀ x ∈ K p,
            ‖iteratedFDeriv ℝ k (ChartBridge.Christoffel.chartChristoffel (g t) p i j l) x‖ ≤ Bk)) ∧
        (∀ p ∈ S, ∀ t ∈ J, ∀ q ∈ (extChartAt I p).source,
          extChartAt I p q ∈ K p → ∀ u v : E,
            ‖chartChristoffelContraction (g t) p u v (extChartAt I p q)‖ ≤
              B * ‖u‖ * ‖v‖) := by
  classical
  obtain ⟨ρ, hρ, S, K, hK, hcover⟩ :=
    DifferentialGeometry.Topology.exists_finite_extChartAt_cover_with_margin (I := I) (M := M)
  have hKtarget (p : S) : K p ⊆ (extChartAt I (p : M)).target := (hK p p.property).2
  have hKcompact (p : S) : IsCompact (K p) := (hK p p.property).1
  obtain ⟨C₀, hC₀, hcomp⟩ := hg.exists_chart_norm_comparison_on_compact hJreg hJc
    (fun p : S => (p : M)) (fun p => K p) (fun p => hKtarget p) (fun p => hKcompact p)
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀le : C₀ ≤ C := le_max_right _ _
  have hCint (p : S) : K p ⊆ interior (extChartAt I (p : M)).target := by
    rw [(isOpen_extChartAt_target (I := I) (p : M)).interior_eq]
    exact hKtarget p
  obtain ⟨B, hB, hcontr⟩ := exists_chartChristoffelContraction_bound_of_metricFamily
    hg hJreg hJc (fun p : S => (p : M)) (fun p => K p) (fun p => hKcompact p) hCint
  have hcontr' : ∀ p ∈ S, ∀ t ∈ J, ∀ q ∈ (extChartAt I p).source,
      extChartAt I p q ∈ K p → ∀ u v : E,
        ‖chartChristoffelContraction (g t) p u v (extChartAt I p q)‖ ≤
          B * ‖u‖ * ‖v‖ := by
    intro p hp t ht q hq hKq u v
    exact hcontr ⟨p, hp⟩ t ht (extChartAt I p q) hKq u v
  refine ⟨ρ, C, B, hρ, hC, hB.le, S, K, hK, hcover, ?_, ?_, hcontr'⟩
  · intro p hp t ht q hq hKq v
    let e := trivializationAt E (TangentSpace I) p
    have he : q ∈ e.baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    obtain ⟨hlow, hupp⟩ := hcomp ⟨p, hp⟩ t ht (extChartAt I p q) hKq
      (e.continuousLinearMapAt ℝ q v)
    dsimp only at hlow hupp
    rw [(extChartAt I p).left_inv hq, e.symmL_continuousLinearMapAt he] at hlow hupp
    constructor
    · exact hlow.trans (mul_le_mul_of_nonneg_right hC₀le (norm_nonneg _))
    · exact hupp.trans (mul_le_mul_of_nonneg_right hC₀le (Real.sqrt_nonneg _))
  · intro k
    obtain ⟨C₁, hC₁, hb₁⟩ := exists_chartGram_jet_bound_of_metricFamily hg hJreg hJc
      (fun p : S => (p : M)) (fun p => K p) (fun p => hKcompact p) hCint k
    obtain ⟨C₂, hC₂, hb₂⟩ := exists_chartChristoffel_jet_bound_of_metricFamily hg hJreg hJc
      (fun p : S => (p : M)) (fun p => K p) (fun p => hKcompact p) hCint k
    refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_, ?_⟩
    · exact fun p hp i j t ht x hx => (hb₁ ⟨p, hp⟩ i j t ht x hx).trans (le_max_left _ _)
    · exact fun p hp i j l t ht x hx => (hb₂ ⟨p, hp⟩ i j l t ht x hx).trans (le_max_right _ _)

end DifferentialGeometry.Geometry.Metric.Compactness

end
