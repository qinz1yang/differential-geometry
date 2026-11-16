module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate

@[expose] public section

noncomputable section

open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.Seifert

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.DecompositionCertificate

theorem rimCenter_mem_source {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (h : Fin D.handleCount) (b : Bool) (θ : Circle) :
    (θ, ((0 : ℝ), (0 : ℝ))) ∈ (D.rimChart h b).source :=
  (D.rim_source h b).mpr (by simp [rimBox])

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.DecompositionCertificate
