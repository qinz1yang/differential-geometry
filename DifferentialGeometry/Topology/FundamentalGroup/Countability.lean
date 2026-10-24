import DifferentialGeometry.Topology.Covering.FundamentalGroup.Countability

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem fundamentalGroup_countable_of_secondCountableTopology (X : Type*)
    [TopologicalSpace X] [SecondCountableTopology X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace X]
    (x : X) : Countable (FundamentalGroup X x) := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨B, hBopen, hBpc, hBnull, hBbasis⟩ :=
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.uc_pi1_countable_basis_refinement X
  obtain ⟨S, hS, f, hf⟩ :=
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.fundamentalGroup_countable_surjection_of_nullHomotopic_basis
      X x B hBopen hBpc hBnull hBbasis
  exact Function.Surjective.countable hf

end DifferentialGeometry.Topology
