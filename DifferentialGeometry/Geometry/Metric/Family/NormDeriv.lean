module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Metric

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def metricVariationReaction
    (g : SmoothRiemannianMetric I M) (x : M)
    (Q W : TensorField.Tensor0SSpace 2 I x) : ℝ :=
  metricVariationPairing0S (I := I) g x 2 Q W W

theorem hasDerivAt_normSq_metricFamily {x : M} {t : ℝ}
    (g : ℝ → SmoothRiemannianMetric I M)
    (W : ℝ → TensorField.Tensor0SSpace 2 I x) (Wdot : TensorField.Tensor0SSpace 2 I x)
    (Q : TensorField.Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : ℝ => (g r).inner x X Y)
        ((-2 : ℝ) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hW : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : ℝ => W r (fun a : Fin 2 => if a = 0 then X else Y))
        (Wdot (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    HasDerivAt
      (fun r : ℝ => normSq0S (g r) x 2 (W r))
      (metricVariationReaction (g t) x Q (W t) +
        2 * inner0S (g t) x 2 Wdot (W t)) t := by
  have hW' : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : ℝ => W r v) (Wdot v) t := by
    intro v
    have hv : v = (fun a : Fin 2 => if a = 0 then v 0 else v 1) := by
      funext a
      fin_cases a <;> simp
    rw [hv]
    exact hW (v 0) (v 1)
  have h := hasDerivAt_inner0S_of_metric_variation
    (I := I) (s := 2) g Q W W Wdot Wdot hg hW' hW'
  rw [← inner0S_symm (I := I) (s := 2) (g t) x Wdot (W t)] at h
  refine h.congr_deriv ?_
  rw [metricVariationReaction]
  ring

end Metric
end Geometry
end DifferentialGeometry
