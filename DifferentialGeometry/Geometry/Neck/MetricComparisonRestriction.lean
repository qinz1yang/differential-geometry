module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

section Restriction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def MetricComparisonOn.mono {h : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M} {F : N → M} {U U' : Set N} {times : Set ℝ}
    {order order' : ℕ} {eps eps' : ℝ}
    (C : MetricComparisonOn h g F U times order eps)
    (hU : U' ⊆ U) (horder : order' ≤ order) (heps : eps ≤ eps') :
    MetricComparisonOn h g F U' times order' eps' where
  pullback := C.pullback
  pullback_eq s y hy := C.pullback_eq s y (hU hy)
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ b s hs y hy := C.jet_succ b s hs y (hU hy)
  equivalence := by
    intro s hs y hy v
    have hnn : 0 ≤ (h s).inner y v v := DifferentialGeometry.metric_inner_self_nonneg (h s) y v
    obtain ⟨hlo, hhi⟩ := C.equivalence s hs y (hU hy) v
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hnn
    · exact mul_le_mul_of_nonneg_right (by linarith) hnn
  close a b hab s hs y hy :=
    le_trans (C.close a b (hab.trans horder) s hs y (hU hy)) heps

end Restriction

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
