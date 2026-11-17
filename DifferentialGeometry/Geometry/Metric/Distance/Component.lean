module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianBallOf_subset_connectedComponent (g : SmoothRiemannianMetric I M) (x : M)
    (ρ : ℝ) : riemannianBallOf g x ρ ⊆ connectedComponent x := by
  intro y hy
  have hρ : 0 < ρ := by
    by_contra h
    change riemannianEDistOf (I := I) g x y < ENNReal.ofReal ρ at hy
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp h)] at hy
    exact ENNReal.not_lt_zero hy
  have hx : x ∈ riemannianBallOf (I := I) g x ρ := by
    change riemannianEDistOf (I := I) g x x < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  exact IsPreconnected.subset_connectedComponent
    (DifferentialGeometry.isPathConnected_riemannianBallOf g x hρ).isConnected.isPreconnected hx hy


theorem riemannianClosedBallOf_subset_connectedComponent (g : SmoothRiemannianMetric I M) (x : M) (R : ℝ) :
    riemannianClosedBallOf g x R ⊆ connectedComponent x := by
  intro y hy
  refine riemannianBallOf_subset_connectedComponent g x (max R 0 + 1) ?_
  change riemannianEDistOf g x y < ENNReal.ofReal (max R 0 + 1)
  exact lt_of_le_of_lt (hy.trans (ENNReal.ofReal_le_ofReal (le_max_left R 0)))
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))

end DifferentialGeometry
