import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Topology.Manifold.ConnectedComponent

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem closedBall_subset_interior_of_isCompact_connectedComponent
    (g : SmoothRiemannianMetric I M) (x : M) {U : Set M}
    (hU : U = connectedComponent x) (hK : IsCompact U) (r : ℝ) :
    riemannianClosedBallOf g x r ⊆ interior U ∧
      IsCompact (riemannianClosedBallOf g x r) := by
  have hopen : IsOpen U := hU ▸ (connectedComponentOpen (I := I) x).isOpen
  have hsub : riemannianClosedBallOf g x r ⊆ U := by
    intro y hy
    have hr : ENNReal.ofReal r < ENNReal.ofReal (max r 0 + 1) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      linarith [le_max_left r 0]
    exact hU.symm ▸ edistOf_ball_subset_connCompOpen g x (max r 0 + 1) (hy.trans_lt hr)
  exact ⟨by rw [hopen.interior_eq]; exact hsub,
    hK.of_isClosed_subset (isClosed_riemannianClosedBallOf g x r) hsub⟩

end DifferentialGeometry.Geometry.Metric
