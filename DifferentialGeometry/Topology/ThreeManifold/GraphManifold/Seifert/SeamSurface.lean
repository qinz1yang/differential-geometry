module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Gluing

public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation



variable {W : CompactCarrier.{u}} (T : TorusPresentation W)

theorem cutMap_mem_seamSurface_block {k : Fin T.pairing.count}
    {x : T.cutCarrier.Carrier} (hx : x ∈ T.pairing.gluing.block k) :
    T.cutMap x ∈ T.seamSurface k := by
  rcases hx with hx | hx
  · refine ⟨(T.pairing.leftParam k).symm ⟨x, hx⟩, ?_⟩
    rw [seamTorus_eq_cutMap, Homeomorph.apply_symm_apply]
  · refine ⟨(T.pairing.matching k).symm ((T.pairing.rightParam k).symm ⟨x, hx⟩), ?_⟩
    rw [seamTorus_eq_cutMap_right, Diffeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation
