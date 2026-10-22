import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

abbrev StandardConnectedSumPresentation (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :=
  PoincareStandardPresentation M

abbrev isStandardConnectedSum (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop :=
  isPoincareStandard M

theorem isStandardConnectedSum_of_diffeomorph
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hN : isStandardConnectedSum N) :
    isStandardConnectedSum M :=
  isPoincareStandard_of_diffeomorph f hN

theorem isStandardConnectedSum_of_standard_factor (M : ConnectedClosedOrientedManifold.{u} 3)
    (h : isStandardFactor M) : isStandardConnectedSum M.Carrier :=
  isPoincareStandard_of_standard_factor M h

end DifferentialGeometry.Topology
