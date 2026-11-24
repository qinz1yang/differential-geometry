module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHyp
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphCover
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphPairs
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphFoldData

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

namespace Sph

section Geometry

variable {W : CompactCarrier.{u}} {d : SeifertData} (C : SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi)
  (D : (C.closedSphShape hc h3 hχ).FoldData) (L : SphLayout (sphDatum C hc h3 hχ D))

def closedTriangleSphGeometry [CompactSpace (W.pieceInterior ⊤)] : W.InteriorGeometry ⊤ := by
  letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
  exact sphGeometry (sphFoldMap L C hc h3) (sphFoldMap_period C hc h3 hχ D L)
    (isOpen_sphBase L) (fun _ hx => isLocalDiffeomorphAt_sphFoldMap C hc h3 hχ D L hx)
    (surjective_sphFoldMap C hc h3 hχ D L)
    (fun _ _ hx hx' h => foldRel_of_sphFoldMap_eq C hc h3 hχ D L hx hx' h)

theorem closedTriangleSphGeometry_model [CompactSpace (W.pieceInterior ⊤)] :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (closedTriangleSphGeometry C hc h3 hχ D L).model = closedTable ⟨d, hc⟩ := by
  rw [← d.closedConnectionModel_thurston hc h3, d.closedConnectionModel_of_sph hχ]
  rfl

end Geometry

section Decomposition

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {d : SeifertData}
  (C : SeifertBlockCharts (NoCuts.carrier Q) d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi)
  (D : (C.closedSphShape hc h3 hχ).FoldData) (L : SphLayout (sphDatum C hc h3 hχ D))

def closedTriangleSphDecomposition : GeometricDecomposition Q where
  carrier := NoCuts.carrier Q
  components := NoCuts.components Q
  boundary := NoCuts.boundary Q
  smoothGluing := NoCuts.smoothGluing Q
  reconstruction := NoCuts.reconstruction Q
  incompressible := fun i => i.elim0
  leftPiece := fun i => i.elim0
  rightPiece := fun i => i.elim0
  left_owned := fun i => i.elim0
  right_owned := fun i => i.elim0
  geometry _ :=
    letI : CompactSpace ((NoCuts.carrier Q).pieceInterior ⊤) := by
      have h : (((NoCuts.carrier Q).pieceInterior ⊤ : TopologicalSpace.Opens Q.Carrier) :
          Set Q.Carrier) = univ :=
        eq_univ_of_forall fun _ => ⟨trivial, BoundarylessManifold.isInteriorPoint⟩
      exact isCompact_iff_compactSpace.mp (by rw [h]; exact isCompact_univ)
    closedTriangleSphGeometry C hc h3 hχ D L

theorem closedTriangleBlockGeometry_of_sph (B : SeifertBlock (NoCuts.carrier Q) d)
    (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi) :
    Nonempty (GeometricDecomposition Q) := by
  obtain ⟨C⟩ := B.nonempty_seifertBlockCharts_of_ports_eq_zero hc
  obtain ⟨D⟩ := CompactShape.exists_foldData_spherical (C.closedSphShape hc h3 hχ)
    (C.closedSphShape_curv hc h3 hχ)
  obtain ⟨L⟩ := exists_sphLayout (sphDatum C hc h3 hχ D)
  exact ⟨closedTriangleSphDecomposition C hc h3 hχ D L⟩

end Decomposition

theorem closedTriangleBlockGeometry_sph :
    ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData), d.ports = 0 →
      d.cones.length = 3 → 0 < d.orbChi → SeifertBlock (NoCuts.carrier Q) d →
        Nonempty (GeometricDecomposition Q) :=
  fun _ _ hc h3 hχ B => closedTriangleBlockGeometry_of_sph B hc h3 hχ

end Sph

theorem closedTriangleBlockGeometry : ClosedTriangleBlockGeometry.{u} :=
  Hyp.closedTriangleBlockGeometry_of_spherical Sph.closedTriangleBlockGeometry_sph

end ClosedTriangle

end DifferentialGeometry.Topology.ThreeManifold.Seifert
