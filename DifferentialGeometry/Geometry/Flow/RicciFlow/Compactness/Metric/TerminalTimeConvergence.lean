module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.InitialMetricTimeBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Evaluation

public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricCPConvergenceOn_at_terminal_times_of_finite_ricci_bounds
    (U : Set M) (hU : IsOpen U) (R : SmoothRiemannianMetric I M)
    (N : ℕ) {T Λ K : ℝ} (hT : 0 ≤ T) (hΛ : 1 ≤ Λ) (hK : 0 ≤ K)
    (A : ℕ → ℝ) (hA : ∀ q, 1 ≤ q → q ≤ N → 0 ≤ A q)
    (D : ℕ → Analysis.TimeInterval.RealTimeInterval) (age : ℕ → ℝ)
    (hage : ∀ i, 0 ≤ age i) (hageT : ∀ i, age i ≤ T)
    {b : ℝ} (hb : 0 < b) (hlim : Tendsto age atTop (𝓝 b))
    (hcarrier : ∀ i, Icc 0 (age i) ⊆ (D i).carrier)
    (hregular : ∀ i, Ioo 0 (age i) ⊆ (D i).regular)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ i, IsSolutionOn (S i) (D i))
    (hgram : ∀ i (x₀ : M) (j k : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          ((S i).metric p.1) x₀ p.2 j k)
        (Icc 0 (age i) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hequiv : ∀ i, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn U R ((S i).metric 0) Λ)
    (hjets : ∀ i q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q ((S i).metric 0) R x ≤ A q)
    (hRic : ∀ i, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U 0 (age i) (fun _ t => (S i).metric t) N K)
    {V : Set M} (hV : IsCompact V) (hVU : V ⊆ U)
    (g : ℝ → SmoothRiemannianMetric I M) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, ∀ q : ℕ, q ≤ N → ∀ x ∈ V,
      metricDerivNorm q (g s) (g t) R x ≤ L * |s - t|)
    (hconv : ∀ t ∈ Ico 0 b, MetricCPConvergenceOn V N (fun i => (S i).metric t) (g t) R) :
    MetricCPConvergenceOn V N (fun i => (S i).metric (age i)) (g b) R := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨B, hB, hbound⟩ := exists_metricDerivNormSupOn_time_lipschitz_of_initial_bounds
    U hU R N T Λ K hT hΛ hK A hA
  exact metricCPConvergenceOn_at_terminal_times_of_time_lipschitz
    (G := fun i => (S i).metric) (g := g) (R := R) (K := V) (hK := hV)
    (a := 0) (b := b) (hab := hb) (p := N) (L := B) (L' := L) (hL := hB) (hL' := hL)
    (hconv := hconv) (hlip := hlip) (time := age) (htime := hlim)
    (hseq := Eventually.of_forall fun i s hs t ht q hq x hx =>
      le_trans (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hV hq ((S i).metric s) ((S i).metric t) R hx)
        (hbound (D i) (age i) (hage i) (hageT i) (hcarrier i) (hregular i)
          (S i) (hS i) (hgram i) (hequiv i) (hjets i) (hRic i) V hVU s hs t ht))

end DifferentialGeometry.RicciFlow
