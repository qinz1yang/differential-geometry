import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactTypeMetric74
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypes
import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpaceOCX
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonBase
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore74

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem wholeCarrier_val_isSmoothEmbedding74 (P : ConnectedClosedOrientedManifold.{0} 3) :
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : WholeCarrier P → P.Carrier) := by
  have hid : IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞ (id : WholeCarrier P → WholeCarrier P) :=
    IsSmoothEmbedding.id
  let e : WholeCarrier P ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ P.Carrier := wholeDiffeomorph P
  have h := Manifold.IsSmoothEmbedding.diffeomorph_comp_fromHalfSpace hid e
  have hfun : (⇑e ∘ id) = (Subtype.val : WholeCarrier P → P.Carrier) := funext fun y =>
    (wholePiece P).diffeomorphOfRangeEqUniv_apply (wholePiece_range P) y
  rwa [hfun] at h

def SolidParam74.ofClosedDiffeo74 {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    [IsManifold I3 ∞ X] (P : ConnectedClosedOrientedManifold.{0} 3) (Φ : X ≃ₘ⟮I3, I3⟯ P.Carrier) :
    SolidParam74.{0, 0} (univ : Set X) where
  Piece := WholeCarrier P
  param := fun y => Φ.symm y.1
  embedding := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp
    (𝓡∂ 3) (𝓡 3) (Subtype.val : WholeCarrier P → P.Carrier)
    (wholeCarrier_val_isSmoothEmbedding74 P) Φ.symm
  range_eq := by
    refine eq_univ_of_forall fun x => ⟨(wholeHomeomorph P).symm (Φ x), ?_⟩
    change Φ.symm (Φ x) = x
    exact Φ.symm_apply_apply x

theorem nonempty_selectedCore74_ofCompactModel {X : Type} [TopologicalSpace X]
    [ChartedSpace E3 X] [IsManifold I3 ∞ X] {oM : ManifoldOrientation I3 X 3} {Nc : Type}
    [TopologicalSpace Nc] [ChartedSpace E3 Nc] {A : Set X} (h : CompactModelSublevel oM Nc A) :
    Nonempty (SelectedSmoothCore74.{0, 0} A) := by
  obtain ⟨hA, -, -, P, hP, Φ, -⟩ := h
  subst hA
  obtain ⟨g, hg⟩ := exists_nonneg_metric_of_isCompactNonnegativeType74 P hP
  exact ⟨.closed (SolidParam74.ofClosedDiffeo74 P Φ) P g hg (wholeDiffeomorph P)
    (wholePiece_boundary P)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
