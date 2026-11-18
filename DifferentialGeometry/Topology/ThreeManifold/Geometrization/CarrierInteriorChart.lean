module

public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.RegularSublevel
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

variable {W : CompactCarrier.{u}}

theorem exists_chart_coord_pos_of_isInteriorPoint {x : W.Carrier} (hx : W.model.IsInteriorPoint x)
    {U : Set W.Carrier} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ φ : PartialDiffeomorph W.model (𝓡 3) W.Carrier (EuclideanSpace ℝ (Fin 3)) ∞,
      x ∈ φ.source ∧ φ.source ⊆ U ∧ ∀ y ∈ φ.source, 0 < φ y 0 := by
  let c := DifferentialGeometry.Manifold.interiorChart W.model ∞ x
  let D := SmoothBoundaryAtlas.affineDiffeomorph
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    ((1 - c x 0) • EuclideanSpace.single 0 1)
  let ψ := c.trans D.toPartialDiffeomorph
  have hψx : ψ x 0 = 1 := by
    change (c x + (1 - c x 0) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 = 1
    simp
  have hxc : x ∈ c.source := ⟨mem_chart_source _ x, (W.model.isInteriorPoint_iff).mp hx⟩
  have hxψ : x ∈ ψ.source := ⟨hxc, Set.mem_univ _⟩
  let V := (ψ.source ∩ ψ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0}) ∩ U
  have hV : IsOpen V :=
    (ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source
      (isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous))).inter hU
  let φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict ψ V hV
  exact ⟨φ, ⟨hxψ, ⟨hxψ, by simp [hψx]⟩, hxU⟩, fun y hy => hy.2.2, fun y hy => hy.2.1.2⟩

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
