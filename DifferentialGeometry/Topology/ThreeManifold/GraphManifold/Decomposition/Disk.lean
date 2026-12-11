module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskFaceCharts : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  Handle.closedCellChartedSpaceSucc 1

local instance diskFaceSmooth : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) := Handle.closedCellIsManifold 1

namespace Decomposition.Disk

variable {W : CompactCarrier.{u}}

def fold {count : ℕ} {ball : Fin count → CompactCarrier.{u}}
    (map : ∀ i, C((ball i).Carrier, W.Carrier)) (x : Σ i, (ball i).Carrier) : W.Carrier :=
  map x.1 x.2

theorem fold_surjective {count : ℕ} {ball : Fin count → CompactCarrier.{u}}
    {map : ∀ i, C((ball i).Carrier, W.Carrier)}
    (covers : ⋃ i, range (map i) = univ) : Surjective (fold map) := by
  intro x
  have hx : x ∈ ⋃ i, range (map i) := covers ▸ mem_univ x
  obtain ⟨i, y, hy⟩ := mem_iUnion.mp hx
  exact ⟨⟨i, y⟩, hy⟩

theorem fold_face {count : ℕ} {ball : Fin count → CompactCarrier.{u}}
    {map : ∀ i, C((ball i).Carrier, W.Carrier)}
    {face : ∀ i, Bool → ClosedCell 2 → (ball i).Carrier}
    {next : Fin count ≃ Fin count}
    {matching : Fin count → (ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2)}
    (face_eq : ∀ i z, map i (face i true z) =
      map (next i) (face (next i) false (matching i z)))
    (i : Fin count) (z : ClosedCell 2) :
    fold map ⟨i, face i true z⟩ =
      fold map ⟨next i, face (next i) false (matching i z)⟩ :=
  face_eq i z

def boundaryCertificate (external : Geometrization.GraphPresentation.BoundaryTori W 1)
    (boundary_exhausted : W.model.boundary W.Carrier = external.image) :
    MixedBoundaryCertificate W :=
  MixedBoundaryCertificate.ofTori external boundary_exhausted

end Decomposition.Disk

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
