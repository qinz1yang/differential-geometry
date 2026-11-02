import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import DifferentialGeometry.Geometry.Metric.Family.Basic
import DifferentialGeometry.Geometry.Metric.Family.UniformComparison

set_option autoImplicit false
noncomputable section

open Set Filter Manifold Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]

theorem eventually_comparison_of_window [CompactSpace M]
    (G : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) (hG : MetricFamilySmoothOn D G)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJD : J ⊆ D.carrier) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (f : ℝ × M → M) (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ f (J ×ˢ univ))
    (hid : ∀ x, f (t₀, x) = x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[J] t₀, ∀ (p : M) (w : TangentSpace I p),
      (G t₀).inner p w w ≤ Real.exp ε *
          (G s).inner (f (s, p)) (mfderiv I I (fun x => f (s, x)) p w)
            (mfderiv I I (fun x => f (s, x)) p w) ∧
      (G s).inner (f (s, p)) (mfderiv I I (fun x => f (s, x)) p w)
          (mfderiv I I (fun x => f (s, x)) p w) ≤ Real.exp ε * (G t₀).inner p w w := by
  filter_upwards [DifferentialGeometry.Geometry.Curvature.eventually_uniform_pullback_comparison
    (I := I) (M := M) G D hG hJ hJD ht₀ f hf hid hε] with s hs p w
  constructor
  · have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    calc
      (G t₀).inner p w w = Real.exp ε * (Real.exp (-ε) * (G t₀).inner p w w) := by
        rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp ε * (G s).inner (f (s, p))
            (mfderiv I I (fun x => f (s, x)) p w)
            (mfderiv I I (fun x => f (s, x)) p w) :=
        mul_le_mul_of_nonneg_left (hs p w).1 (le_of_lt (Real.exp_pos ε))
  · exact (hs p w).2

end DifferentialGeometry.RicciFlow.LongTime
