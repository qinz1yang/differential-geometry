module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate

public section

noncomputable section

open DifferentialGeometry.Topology.ThreeManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.DecompositionCertificate

theorem rimCenter_mem_source {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    (D : DecompositionCertificate W E) (h : Fin D.handleCount) (b : Bool) (θ : Circle) :
    (θ, ((0 : ℝ), (0 : ℝ))) ∈ (D.rimChart h b).source :=
  (D.rim_source h b).mpr (by simp [rimBox])

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.DecompositionCertificate
