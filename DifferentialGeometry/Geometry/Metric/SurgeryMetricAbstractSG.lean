import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import DifferentialGeometry.Geometry.Metric.QuadraticComparison

set_option autoImplicit false
noncomputable section
open Set Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem continuous_tangentMap_family [IsManifold I ∞ M] (f : ℝ × M → M)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ f) :
    Continuous (fun p : ℝ × TangentBundle I M =>
      (TotalSpace.mk' E (f (p.1, p.2.proj))
        (mfderiv I I (fun x => f (p.1, x)) p.2.proj p.2.2) : TangentBundle I M)) := by
  exact DifferentialGeometry.Geometry.Metric.continuous_tangentMap_family f hf

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]

theorem exists_near_id_quadratic (h : SmoothRiemannianMetric I M) (f : ℝ × M → M)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ f) (σ₀ : ℝ) (hid : ∀ x, f (σ₀, x) = x)
    {K : Set M} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ, |σ - σ₀| < δ → ∀ x ∈ K, ∀ u : TangentSpace I x,
      h.inner (f (σ, x)) (mfderiv I I (fun y => f (σ, y)) x u)
          (mfderiv I I (fun y => f (σ, y)) x u) ≤ Real.exp ε * h.inner x u u := by
  exact DifferentialGeometry.Geometry.Metric.exists_eventually_quadratic_le_of_eq_id
    h f hf σ₀ hid hK hε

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
