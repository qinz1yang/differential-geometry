module

public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem eventually_sectionalBoundedBelowAt_original_scale
    {M : ℕ → Type*} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
    [∀ α, IsManifold I ∞ (M α)]
    (g : ∀ α, SmoothRiemannianMetric I (M α)) (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x)
    (Hs : ℕ → ℝ) (hHs : Tendsto Hs atTop atTop)
    (hbd : ∀ α (p : M α), ∀ y ∈ @Metric.ball (M α)
        ((mM α).rescale (ρ α p)⁻¹ (inv_pos.mpr (hρ α p))).toPseudoMetricSpace p (Hs α),
      SectionalBoundedBelowAt (scaleMetric ((ρ α p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ α p)) 2)
        (g α)) y (-((Hs α)⁻¹ ^ 2)))
    (V : ℝ) :
    ∃ α₁ : ℕ, ∀ α, α₁ < α → ∀ p : M α, ∀ s : ℝ, 0 < s → s ≤ V →
      ∀ y ∈ Metric.ball p (400 * (s * ρ α p)),
        SectionalBoundedBelowAt (g α) y (-((1 / 60) ^ 2 * (s * ρ α p)⁻¹ ^ 2)) :=
  eventually_sectionalBound_of_sequential_normalized_bound g ρ hρ
    (fun a ha z => ⟨id, strictMono_id, fun j => Hs (a j), hHs.comp ha,
      fun j y hy => hbd (a j) (z j) y hy⟩) V

end DifferentialGeometry.Geometry.Riemannian
