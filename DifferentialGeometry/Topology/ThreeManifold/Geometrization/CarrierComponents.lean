module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.Connected.OpenPartition
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.RegularSublevel
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

universe u v

theorem Components.interior_nonempty {C : CompactCarrier.{u}} (D : C.Components) :
    Nonempty C.interior := by
  let i : Fin D.count := ⟨0, D.count_pos⟩
  let := D.interior_connected i
  let x : C.pieceInterior (D.piece i) := Classical.choice inferInstance
  exact ⟨⟨x.val, x.property.2⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

section CarrierInteriorChart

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
end

end CarrierInteriorChart

section CarrierModelRange

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

namespace CarrierModel

theorem range_model (k : CarrierModel) :
    range k.model = univ ∨ ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ ≠ 0 ∧
      range k.model = {w | 0 ≤ ℓ w} := by
  cases k with
  | closed => exact Or.inl (ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 3))
  | withBoundary =>
    refine Or.inr ⟨EuclideanSpace.proj 0, fun h => ?_, ?_⟩
    · have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
        L (EuclideanSpace.single 0 1)) h
      simp at this
    · change range (𝓡∂ 3) = _
      rw [range_modelWithCornersEuclideanHalfSpace]
      rfl

end CarrierModel
end DifferentialGeometry.Topology.ThreeManifold
end

end CarrierModelRange
