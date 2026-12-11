/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerSeams
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusCircleHomology
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusHomologyCarrying

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem carriesFundamentalGroupOnto_or_boundsDiskIn_of_disjoint
    {S K G : Set E3} (hS : IsTopologicalSolidTorus S) (hT : IsPLTorus (frontier S))
    (hK : IsPLSphere 1 K) (hKS : K ⊆ frontier S) (hKgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K S)
    (hG : IsPLSphere 1 G) (hGS : G ⊆ frontier S) (hGK : Disjoint G K) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto G S ∨ boundsDiskIn G (frontier S) := by
  have hSc : IsClosed S := by
    obtain ⟨φ⟩ := hS
    have : CompactSpace S := φ.symm.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hTS : frontier S ⊆ S := hSc.frontier_subset
  by_cases hGsep : IsPreconnected (frontier S \ G)
  · left
    have hKsep : IsPreconnected (frontier S \ K) := by
      by_contra hsep
      obtain ⟨Δ, r, hr, hΔ, hKΔ⟩ :=
        hT.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hK hKS hsep
      have hKsub : K ⊆ Δ := by
        rw [hKΔ, ← hr.image_eq]
        exact image_mono fun x hx => hx.1
      exact hS.not_carriesFundamentalGroupOnto_of_subset_isPLBall (n := 2) ⟨r, hr⟩
        (hΔ.trans hTS) hK.nonempty hKsub hKgen
    have hKc : CarriesFirstHomologyOnto K S :=
      hKgen.carriesFirstHomologyOnto hK.nonempty hS.isPathConnected
    have hGc' : CarriesFirstHomologyOnto (id '' G) S :=
      hT.carriesFirstHomologyOnto_image_of_disjoint (φ := id) hK hKS hG hGS hGK hKsep hGsep
        continuous_id.continuousOn (fun _ _ _ _ h => h) (by simpa using hTS) (by simpa using hKc)
    have hGc : CarriesFirstHomologyOnto G S := by simpa using hGc'
    exact hGc.carriesFundamentalGroupOnto_of_isTopologicalSolidTorus hS hG.isPathConnected_one
  · right
    exact hT.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hG hGS hGsep

end DifferentialGeometry.Topology.PiecewiseLinear
