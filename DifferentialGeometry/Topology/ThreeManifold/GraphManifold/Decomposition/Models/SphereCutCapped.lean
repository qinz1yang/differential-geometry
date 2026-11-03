module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCapped
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugCapping

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_standardSphereCutCapped :
    ∃ (W : CompactCarrier.{u}) (S : SphereSeam W) (E : BoundaryTori W 2),
      W.kind = .withBoundary ∧ Nonempty (SphereCutCapped W S E) := by
  rcases exists_fibrePlugCapping.{u} with ⟨W, P, _, _, _, d, htail⟩
  rcases htail.2.2.2.2.2.2.2 with ⟨δ, hδ, hδ1, C, B, hn, h2, fold, hbody⟩
  rcases hbody.2.2.2.2.2.2.2.2 with ⟨K⟩
  have hs := htail.2.2.2.2.1
  have hI := htail.2.2.2.2.2.1
  refine ⟨W, ⟨d, hs, hI⟩, ?_⟩
  rw [← htail.2.2.2.1]
  exact ⟨P.toTorus.external.shrink hδ hδ1, htail.1,
    ⟨⟨C, B, hn, h2, fold, hbody.1, hbody.2.1, hbody.2.2.1, hbody.2.2.2.1,
      hbody.2.2.2.2.1, hbody.2.2.2.2.2.1,
      fun {x y} hxy => (hbody.2.2.2.2.2.2.1 x y).mp hxy, B.sphereCapCarrier, K⟩⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
