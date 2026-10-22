import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimDomainComponents74
import DifferentialGeometry.Topology.Manifold.OneManifold.CircleKernelExampleBCF

set_option autoImplicit false

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology.SmoothCompactOneDomain_BCF

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem circle_components_R74 :
    ∃ D : SmoothCompactOneDomain_BCF unitCircle_BCF, Nonempty (ActualComponent D.carrier) ∧
      ∀ c : ActualComponent D.carrier, ∃ j : Fin D.l, c.1 = range (D.loop j) := by
  obtain ⟨D, -, hm, hl⟩ := exists_compactOneDomain_circle_BCF
  refine ⟨D, ⟨D.componentEquiv74 (Sum.inr ⟨0, hl⟩)⟩, fun c => ?_⟩
  obtain ⟨i, hi⟩ := D.componentEquiv74.surjective c
  rcases i with k | j
  · exact (hm ▸ k).elim0
  · exact ⟨j, by rw [← hi]; rfl⟩

end DifferentialGeometry.Topology.SmoothCompactOneDomain_BCF
