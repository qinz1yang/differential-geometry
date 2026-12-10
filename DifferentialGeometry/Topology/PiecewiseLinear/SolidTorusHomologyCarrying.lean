/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.TopologicalSolidTorusHomology
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusFundamentalGroup

public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem CarriesFirstHomologyOnto.carriesFundamentalGroupOnto_of_isTopologicalSolidTorus
    {G S : Set E3} (hH : CarriesFirstHomologyOnto G S)
    (hS : IsTopologicalSolidTorus S) (hG : IsPathConnected G) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto G S := by
  refine ⟨hH.1, fun hGS x γ => ?_⟩
  let i : C(G, S) := ⟨inclusion hGS, continuous_inclusion hGS⟩
  let _ : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.mp hG
  obtain ⟨a, ha⟩ := hH.2 hGS (hurewiczOne (i x) γ).toAdd
  obtain ⟨β, hβ⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  refine ⟨β, hS.hurewiczOne_injective (i x) ?_⟩
  apply Multiplicative.toAdd.injective
  rw [hurewiczOne_map, hβ]
  exact ha

theorem IsTopologicalSolidTorus.nonempty_fundamentalGroup_equiv_int
    {S : Set E3} (hS : IsTopologicalSolidTorus S) (x : S) :
    Nonempty (FundamentalGroup S x ≃* Multiplicative ℤ) :=
  ⟨hS.fundamentalGroupEquivInt x⟩

end DifferentialGeometry.Topology.PiecewiseLinear
