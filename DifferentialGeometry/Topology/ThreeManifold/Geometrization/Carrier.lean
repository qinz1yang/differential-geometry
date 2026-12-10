module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Geometry.Thurston.Transport
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.InteriorZeroExtension
public import DifferentialGeometry.Topology.Manifold.Orientation

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

inductive CarrierModel
  | closed | withBoundary

abbrev CarrierModel.Space : CarrierModel → Type
  | .closed => EuclideanSpace ℝ (Fin 3)
  | .withBoundary => EuclideanHalfSpace 3

instance (k : CarrierModel) : TopologicalSpace k.Space := by
  cases k
  · exact inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 3)))
  · exact inferInstanceAs (TopologicalSpace (EuclideanHalfSpace 3))

abbrev CarrierModel.model (k : CarrierModel) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) k.Space := by
  cases k with
  | closed => exact 𝓡 3
  | withBoundary => exact 𝓡∂ 3

structure CompactCarrier where
  kind : CarrierModel
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace kind.Space Carrier]
  [smooth : IsManifold kind.model ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [compact : CompactSpace Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  orientation : ManifoldOrientation kind.model Carrier 3

attribute [instance] CompactCarrier.topology CompactCarrier.charts CompactCarrier.smooth
  CompactCarrier.hausdorff CompactCarrier.compact CompactCarrier.secondCountable

namespace CompactCarrier

abbrev model (C : CompactCarrier) := C.kind.model

protected def interior (C : CompactCarrier) : TopologicalSpace.Opens C.Carrier :=
  Manifold.intrinsicInterior C.model ∞ (by simp)

def pieceInterior (C : CompactCarrier) (U : TopologicalSpace.Opens C.Carrier) :
    TopologicalSpace.Opens C.Carrier := U ⊓ C.interior

structure Components (C : CompactCarrier) where
  count : ℕ
  count_pos : 0 < count
  piece : Fin count → TopologicalSpace.Opens C.Carrier
  closed : ∀ i, IsClosed (piece i : Set C.Carrier)
  connected : ∀ i, ConnectedSpace (piece i)
  disjoint : Pairwise (fun i j => Disjoint (piece i : Set C.Carrier) (piece j))
  covers : ⋃ i, (piece i : Set C.Carrier) = Set.univ
  interior_connected : ∀ i, ConnectedSpace (C.pieceInterior (piece i))

instance (C : CompactCarrier) (U : TopologicalSpace.Opens C.Carrier) :
    BoundarylessManifold C.model (C.pieceInterior U) where
  isInteriorPoint' x := C.model.isInteriorPoint_iff_isInteriorPoint_val.mpr x.property.2

theorem Components.piece_compact {C : CompactCarrier} (D : C.Components)
    (i : Fin D.count) : IsCompact (D.piece i : Set C.Carrier) :=
  (D.closed i).isCompact

instance (C : CompactCarrier) (U : TopologicalSpace.Opens C.Carrier) :
    SigmaCompactSpace (C.pieceInterior U) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen C.model
      (C.pieceInterior U).isOpen)

def InteriorGeometry (C : CompactCarrier) (U : TopologicalSpace.Opens C.Carrier) :=
  letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior U)
  letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior U)
  DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) (C.pieceInterior U)

def interiorGeometryOfOriginal (C : CompactCarrier) (U : TopologicalSpace.Opens C.Carrier)
    (g : DifferentialGeometry.Geometry.GeometricStructure C.model (C.pieceInterior U)) :
    C.InteriorGeometry U := by
  letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior U)
  letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior U)
  exact g.pullback (Manifold.interiorAtlasDiffeomorph C.model ∞ (M := C.pieceInterior U)).symm

def Components.Geometry {C : CompactCarrier} (D : C.Components) :=
  (i : Fin D.count) → C.InteriorGeometry (D.piece i)

end CompactCarrier
end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

universe u

section PieceInterior

open DifferentialGeometry.Topology.ThreeManifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contMDiff_extend_zero_pieceInterior (W : CompactCarrier.{u})
    {f : W.pieceInterior ⊤ → V} {K U : Set W.Carrier} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUO : U ⊆ W.pieceInterior ⊤) (hsupp : tsupport f ⊆ Subtype.val ⁻¹' K)
    (hf : letI := DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
      ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ f (Subtype.val ⁻¹' U)) :
    ContMDiff W.model 𝓘(ℝ, V) ∞ (Subtype.val.extend f 0) := by
  refine DifferentialGeometry.Manifold.contMDiff_extend_zero_of_tsupport_subset hK hU hKU hUO hsupp ?_
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  have hid := DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas W.model ∞ (M := W.pieceInterior ⊤)
  exact hf.comp hid.contMDiffOn fun _ hx => hx

end PieceInterior

end DifferentialGeometry.Topology.ThreeManifold.Geometrization
