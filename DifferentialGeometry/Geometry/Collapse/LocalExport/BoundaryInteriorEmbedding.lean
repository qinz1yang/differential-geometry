import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1

variable (W : CompactCarrier.{0})

theorem isInteriorPoint_val_interior_BAUGD (x : W.pieceInterior ⊤) :
    W.model.IsInteriorPoint (x.val : W.Carrier) := by
  have hx : x.val ∈ W.model.interior W.Carrier := by
    rw [← coe_pieceInterior_top_BDRY1 W]
    exact x.property
  exact hx

theorem isSmoothEmbedding_val_interior_BAUGD :
    IsSmoothEmbedding (𝓡 3) W.model ∞ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := by
  have hloc := isLocalDiffeomorph_pieceInterior_val W ⊤
  refine isSmoothEmbedding_of_injective_mfderiv_of_interior_GSF
    (by simp) hloc.contMDiff Topology.IsEmbedding.subtypeVal (fun x => ?_)
    (fun x => isInteriorPoint_val_interior_BAUGD W x)
  have hinv := (hloc x).isInvertible_mfderiv (by simp)
  obtain ⟨e, he⟩ := hinv
  rw [← he]
  exact e.injective

end DifferentialGeometry.Geometry.Collapse
