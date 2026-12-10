module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlat
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHypPairs
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypFoldData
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
  (hχ : d.orbChi < 0) (D : (C.closedHypShape hc h3 hχ).FoldData)

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometryHypFold.hypDatum C hc h3 hχ D

def hypRestrict (y : ClosedTriangleGeometryHypFold.hypDomain (𝒦)) : W.pieceInterior ⊤ := ClosedTriangleGeometryHypFold.hypMap C hc h3 (𝒦) y

theorem isLocalDiffeomorph_hypRestrict :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (hypRestrict C hc h3 hχ D) := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  exact isLocalDiffeomorph_restrict_open (ClosedTriangleGeometryHypFold.hypDomain (𝒦))
    (fun x => ClosedTriangleGeometryHypFold.isLocalDiffeomorphAt_hypMap C hc h3 hχ D x.2)

theorem surjective_hypRestrict : Function.Surjective (hypRestrict C hc h3 hχ D) := by
  intro q
  obtain ⟨x, hx, h⟩ := ClosedTriangleGeometryHypSurj.surjective_hypMap C hc h3 hχ D q
  exact ⟨⟨x, hx⟩, h⟩

def closedTriangleHypGeometry [CompactSpace (W.pieceInterior ⊤)] : W.InteriorGeometry ⊤ := by
  letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
  have hF := isLocalDiffeomorph_hypRestrict C hc h3 hχ D
  have hsurj := surjective_hypRestrict C hc h3 hχ D
  have hcompat := ClosedTriangleGeometryRelation.metricFiberCompatible_of_foldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryHypFold.hypDomain (𝒦))
    (ClosedTriangleGeometryHypFold.hypMap C hc h3 (𝒦)) hF (fun _ _ hy hy' h => ClosedTriangleGeometryHypPairs.foldRel_of_hypMap_eq C hc h3 hχ D hy hy' h)
  exact GeometricStructure.ofFold ((𝒦).m.coneProfile.metric.restrictOpen (ClosedTriangleGeometryHypFold.hypDomain (𝒦)))
    ((ConnectionModel.hasThurstonAtlas_coneProfile (𝒦).m).restrictOpen (ClosedTriangleGeometryHypFold.hypDomain (𝒦)))
    (ConnectionModel.thurston_ne_hyperbolic _) (hypRestrict C hc h3 hχ D) hF hsurj hcompat
    (foldMetric_complete_of_compact _ _ hF hsurj hcompat)

theorem closedTriangleHypGeometry_model [CompactSpace (W.pieceInterior ⊤)] :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (closedTriangleHypGeometry C hc h3 hχ D).model = Seifert.Data.closedTable ⟨d, hc⟩ :=
  d.closedConnectionModel_thurston hc h3

end Geometry

section Decomposition

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {d : Seifert.Data.SeifertData}
  (C : BlockCharts.SeifertBlockCharts (Geometrization.carrier Q) d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)
  (hχ : d.orbChi < 0) (D : (C.closedHypShape hc h3 hχ).FoldData)

def closedTriangleHypDecomposition : GeometricDecomposition Q where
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
    closedTriangleHypGeometry C hc h3 hχ D

theorem closedTriangleBlockGeometry_of_hyp (B : SeifertBlock (Geometrization.carrier Q) d)
    (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : d.orbChi < 0) :
    Nonempty (GeometricDecomposition Q) := by
  obtain ⟨C⟩ := B.nonempty_seifertBlockCharts_of_ports_eq_zero hc
  obtain ⟨D⟩ := CompactShape.exists_foldData_hyperbolic (C.closedHypShape hc h3 hχ)
    (C.closedHypShape_curv hc h3 hχ)
  exact ⟨closedTriangleHypDecomposition C hc h3 hχ D⟩

end Decomposition

theorem closedTriangleBlockGeometry_hyp :
    ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData), d.ports = 0 →
      d.cones.length = 3 → d.orbChi < 0 → SeifertBlock (Geometrization.carrier Q) d →
        Nonempty (GeometricDecomposition Q) :=
  fun _ _ hc h3 hχ B => closedTriangleBlockGeometry_of_hyp B hc h3 hχ

theorem closedTriangleBlockGeometry_of_spherical
    (hsph : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData), d.ports = 0 →
      d.cones.length = 3 → 0 < d.orbChi → SeifertBlock (Geometrization.carrier Q) d →
        Nonempty (GeometricDecomposition Q)) :
    ClosedTriangleBlockGeometry.{u} :=
  closedTriangleBlockGeometry_of_curved closedTriangleBlockGeometry_hyp hsph





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
