/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.FiberCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeAmbientExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightChange
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PointedConvexification

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_convex_image_of_subset_fiber
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {D : Set E} (hD : IsPLBall 2 D) {r : ℝ} (hDr : D ⊆ {x | ℓ x = r})
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hDW : D ⊆ W) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ Convex ℝ (h '' D) ∧
      (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  obtain ⟨e, π, hleft, -, he⟩ := exists_affine_coordinates_of_linear_fiber hdimE ℓ hℓ r
  have hcompact := hD.isPolyhedron.isCompact.image π.continuous_of_finiteDimensional
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hcompact.ne_univ
  have hpD : e z ∉ D := fun hx => hz ⟨e z, hx, hleft z⟩
  have hp : D ∉ 𝓝[{x | ℓ x = r}] (e z) :=
    fun h => hpD (mem_of_mem_nhdsWithin (he z) h)
  obtain ⟨h, -, hh, hfix, hheight, hconvex, -, -, hindex⟩ :=
    exists_isPLHomeomorphOn_convex_image_strict_separation_of_subset_fiber hdimE ℓ hℓ hD hDr
      (he z) hp hW hWopen hDW
  exact ⟨h, hh, hfix, hheight, hconvex, hindex⟩

end DifferentialGeometry.Topology.PiecewiseLinear
