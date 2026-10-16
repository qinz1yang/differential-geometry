import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FibrePlugCapping
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereCutCapped

/-!
Actual nonempty standard-model data for the chapter-fourteen assembly interface.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint GC.Seifert GC.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace GC.GraphManifold.Assembly

theorem exists_standardSphereCutCapped :
    ∃ (W : CompactCarrier.{u}) (S : SphereSeam W) (E : BoundaryTori W 2),
      W.kind = .withBoundary ∧ Nonempty (SphereCutCapped W S E) := by
  -- Shallow eliminations: each conjunctive tail is kept as a single hypothesis and
  -- read through projections, instead of one 30-field dependent elimination.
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

end GC.GraphManifold.Assembly
