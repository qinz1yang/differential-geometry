module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatPairs
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldEuclidFoldData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassApplications
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert



section Geometry

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)
  (h0 : d.orbChi = 0) (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData)

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometryFlatFold.flatDatum C hc h3 h0 D

def flatRestrict (y : ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) : W.pieceInterior ⊤ := ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) y

theorem isLocalDiffeomorph_flatRestrict :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (flatRestrict C hc h3 h0 D) := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  exact isLocalDiffeomorph_restrict_open (ClosedTriangleGeometryFlatFold.flatDomain (𝒦))
    (fun x => ClosedTriangleGeometryFlatFold.isLocalDiffeomorphAt_flatMap C hc h3 h0 D x.2)

theorem surjective_flatRestrict : Function.Surjective (flatRestrict C hc h3 h0 D) := by
  intro q
  obtain ⟨x, hx, h⟩ := surjective_flatMap C hc h3 h0 D q
  exact ⟨⟨x, hx⟩, h⟩

def closedTriangleFlatGeometry [CompactSpace (W.pieceInterior ⊤)] : W.InteriorGeometry ⊤ := by
  letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
  let K := ClosedTriangleGeometryFlatFold.flatDatum C hc h3 h0 D
  have hF := isLocalDiffeomorph_flatRestrict C hc h3 h0 D
  have hsurj := surjective_flatRestrict C hc h3 h0 D
  have hcompat := ClosedTriangleGeometryRelation.metricFiberCompatible_of_foldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K)
    (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) hF (fun _ _ hy hy' h => ClosedTriangleGeometryFlatPairs.foldRel_of_flatMap_eq C hc h3 h0 D hy hy' h)
  exact GeometricStructure.ofFold (K.m.coneProfile.metric.restrictOpen (ClosedTriangleGeometryFlatFold.flatDomain K))
    ((ConnectionModel.hasThurstonAtlas_coneProfile K.m).restrictOpen (ClosedTriangleGeometryFlatFold.flatDomain K))
    (ConnectionModel.thurston_ne_hyperbolic _) (flatRestrict C hc h3 h0 D) hF hsurj hcompat
    (foldMetric_complete_of_compact _ _ hF hsurj hcompat)

theorem closedTriangleFlatGeometry_model [CompactSpace (W.pieceInterior ⊤)] :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (closedTriangleFlatGeometry C hc h3 h0 D).model = Seifert.Data.closedTable ⟨d, hc⟩ :=
  d.closedConnectionModel_thurston hc h3

end Geometry

section Decomposition

variable (Q : ConnectedClosedOrientedManifold.{u} 3)

variable {Q} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts (Geometrization.carrier Q) d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)
  (h0 : d.orbChi = 0) (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData)

def closedTriangleFlatDecomposition : GeometricDecomposition Q where
  carrier := Geometrization.carrier Q
  components := Geometrization.components Q
  boundary := Geometrization.boundary Q
  smoothGluing := Geometrization.smoothGluing Q
  reconstruction := Geometrization.reconstruction Q
  incompressible := fun i => i.elim0
  leftPiece := fun i => i.elim0
  rightPiece := fun i => i.elim0
  left_owned := fun i => i.elim0
  right_owned := fun i => i.elim0
  geometry _ :=
    letI : CompactSpace ((Geometrization.carrier Q).pieceInterior ⊤) := by
      have h : (((Geometrization.carrier Q).pieceInterior ⊤ : TopologicalSpace.Opens Q.Carrier) :
          Set Q.Carrier) = univ :=
        eq_univ_of_forall fun _ => ⟨trivial, BoundarylessManifold.isInteriorPoint⟩
      exact isCompact_iff_compactSpace.mp (by rw [h]; exact isCompact_univ)
    closedTriangleFlatGeometry C hc h3 h0 D

theorem closedTriangleBlockGeometry_of_flat (B : SeifertBlock (Geometrization.carrier Q) d)
    (hc : d.ports = 0) (h3 : d.cones.length = 3) (h0 : d.orbChi = 0) :
    Nonempty (GeometricDecomposition Q) := by
  obtain ⟨C⟩ := B.nonempty_seifertBlockCharts_of_ports_eq_zero hc
  obtain ⟨D⟩ := CompactShape.exists_foldData_flat (C.closedEuclidShape hc h3 h0).toCompactShape rfl
  exact ⟨closedTriangleFlatDecomposition C hc h3 h0 D⟩

end Decomposition

theorem closedTriangleBlockGeometry_flat (Q : ConnectedClosedOrientedManifold.{u} 3)
    (hQ : ∃ d : Seifert.Data.SeifertData, d.ports = 0 ∧ d.cones.length = 3 ∧ d.orbChi = 0 ∧
      Nonempty (SeifertBlock (Geometrization.carrier Q) d)) :
    Nonempty (GeometricDecomposition Q) := by
  obtain ⟨d, hc, h3, h0, ⟨B⟩⟩ := hQ
  exact closedTriangleBlockGeometry_of_flat B hc h3 h0

theorem closedTriangleBlockGeometry_of_curved
    (hhyp : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData), d.ports = 0 →
      d.cones.length = 3 → d.orbChi < 0 → SeifertBlock (Geometrization.carrier Q) d →
        Nonempty (GeometricDecomposition Q))
    (hsph : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData), d.ports = 0 →
      d.cones.length = 3 → 0 < d.orbChi → SeifertBlock (Geometrization.carrier Q) d →
        Nonempty (GeometricDecomposition Q)) :
    ClosedTriangleBlockGeometry.{u} := by
  rintro Q ⟨d, hc, h3, ⟨B⟩⟩
  rcases lt_trichotomy d.orbChi 0 with h | h | h
  · exact hhyp Q d hc h3 h B
  · exact closedTriangleBlockGeometry_of_flat B hc h3 h
  · exact hsph Q d hc h3 h B



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
