module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Geometry.Metric.QuadraticComparison

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]


theorem exists_quadratic_close (G : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ) (τ₀ : ℝ)
    (hτ : τ₀ ∈ A)
    (hcont : ContinuousOn (fun p : ℝ × TangentBundle I M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2) (A ×ˢ univ))
    {K : Set M} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ A, |t - τ₀| < δ → ∀ x ∈ K, ∀ v : TangentSpace I x,
      (G t).inner x v v ≤ Real.exp ε * (G τ₀).inner x v v ∧
        (G τ₀).inner x v v ≤ Real.exp ε * (G t).inner x v v := by
  exact DifferentialGeometry.Geometry.Metric.exists_eventually_quadratic_close_of_continuousOn
    G A τ₀ hτ hcont hK hε

end DifferentialGeometry.RicciFlow.LongTime
