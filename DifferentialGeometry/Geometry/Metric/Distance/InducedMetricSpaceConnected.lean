module

public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

set_option autoImplicit false

open scoped ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem connectedSpace_of_aligned_metric (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (p : M) :
    ConnectedSpace M := by
  have : PathConnectedSpace M := by
    refine ⟨⟨p⟩, fun x y => ?_⟩
    by_contra h
    have hp : IsEmpty (Path x y) := not_nonempty_iff.mp h
    have hinf : riemannianEDistOf g x y = ⊤ := by
      rw [edistOf_iInf]
      exact le_antisymm le_top (le_iInf fun γ => (hp.false γ).elim)
    rw [hmetric] at hinf
    exact ENNReal.ofReal_ne_top hinf
  infer_instance

end DifferentialGeometry
