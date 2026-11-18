module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.StrictJetBounds
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem weighted_error_covariant_norm_tendsto_at_point_of_uniform_perturbation
    (g : ℝ → SmoothRiemannianMetric I M)
    (A B : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (A' : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {V : Set E} (hV : IsOpen V) (hpV : extChartAt I p p ∈ V)
    (hVt : V ⊆ (extChartAt I p).target)
    {J L : Set ℝ}
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (I := I) (g z.1) p i j z.2) (L ×ˢ V))
    (hA : ∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => A z.1 ((extChartAt I p).symm z.2)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z.2))) (J ×ˢ V))
    (hB : ∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun z : ℝ × E => B z.1 ((extChartAt I p).symm z.2)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z.2))) (L ×ˢ V))
    (hunif : ∀ slots : Fin 2 → Fin (Module.finrank ℝ E),
      ∀ Q : Set E, IsCompact Q → Q ⊆ V → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ τ ∈ J, ∀ z ∈ Q,
        ‖iteratedFDeriv ℝ r (fun w => (A' n τ - A τ) ((extChartAt I p).symm w)
          (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm w))) z‖ ≤ ε)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (tau upsilon : ℕ → ℝ) (htau : ∀ n, tau n ∈ J) (hupsilon : ∀ n, upsilon n ∈ L)
    {t u : ℝ} (ht : t ∈ J) (hu : u ∈ L)
    (htlim : Tendsto tau atTop (𝓝 t)) (hulim : Tendsto upsilon atTop (𝓝 u))
    (c alpha beta : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    {c₀ alpha₀ beta₀ : ℝ} (hc₀ : 0 < c₀)
    (hclim : Tendsto c atTop (𝓝 c₀))
    (halim : Tendsto alpha atTop (𝓝 alpha₀)) (hblim : Tendsto beta atTop (𝓝 beta₀))
    (y : ℕ → M) (hy : Tendsto y atTop (𝓝 p)) (a : ℕ) :
    Tendsto (fun n => tensor02CovDerivNormWith (I := I) a
      (alpha n • A' (m n) (tau n) - beta n • B (upsilon n))
      (scaleMetric (c n) (hc n) (g (upsilon n)))
      (scaleMetric (c n) (hc n) (g (upsilon n))) (y n))
      atTop (𝓝 (tensor02CovDerivNormWith (I := I) a
        (alpha₀ • A t - beta₀ • B u)
        (scaleMetric c₀ hc₀ (g u)) (scaleMetric c₀ hc₀ (g u)) p)) := by
  obtain ⟨K, z, hK, hKV, hpK, hzK, hz, heq⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.exists_compact_chart_sequence p hV hpV y hy
  have hn := DifferentialGeometry.Geometry.Metric.weighted_error_covariant_norm_tendsto_of_uniform_perturbation g A B A' p hV hVt
    hgram hA hB hunif m hm tau upsilon htau hupsilon ht hu htlim hulim c alpha beta hc hc₀
    hclim halim hblim hK hKV z hzK hpK hz a
  rw [(extChartAt I p).left_inv (mem_extChartAt_source p)] at hn
  apply hn.congr'
  filter_upwards [heq] with n hn
  rw [hn]


end Generic

end DifferentialGeometry.Geometry.Metric
