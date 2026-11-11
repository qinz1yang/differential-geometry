module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]

def MetricComparisonOn.restrictTimes {h : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M} {F : N → M} {U : Set N}
    {times times' : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps)
    (hsub : times' ⊆ times) (huniq : UniqueDiffOn ℝ times')
    (hdiff : ∀ b, ∀ s ∈ times', ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace J y,
      DifferentiableWithinAt ℝ (fun a => C.jet b a y v) times s) :
    MetricComparisonOn h g F U times' order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ b s hs y hy v := (C.jet_succ b s (hsub hs) y hy v).trans
    (derivWithin_subset hsub (huniq s hs) (hdiff b s hs y hy v)).symm
  equivalence s hs := C.equivalence s (hsub hs)
  close a b hab s hs := C.close a b hab s (hsub hs)

end DifferentialGeometry.Geometry.Metric

end
