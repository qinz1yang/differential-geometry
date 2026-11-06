module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] interiorCharted interiorManifold

variable (W : CompactCarrier.{0})

theorem isInteriorPoint_val_interior (x : W.pieceInterior ⊤) :
    W.model.IsInteriorPoint (x.val : W.Carrier) := by
  have hx : x.val ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact x.property
  exact hx

theorem isSmoothEmbedding_val_interior :
    IsSmoothEmbedding (𝓡 3) W.model ∞ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := by
  have hloc := isLocalDiffeomorph_pieceInterior_val W ⊤
  refine isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) hloc.contMDiff Topology.IsEmbedding.subtypeVal (fun x => ?_)
    (fun x => isInteriorPoint_val_interior W x)
  have hinv := (hloc x).isInvertible_mfderiv (by simp)
  obtain ⟨e, he⟩ := hinv
  rw [← he]
  exact e.injective

end DifferentialGeometry.Geometry.Collapse
