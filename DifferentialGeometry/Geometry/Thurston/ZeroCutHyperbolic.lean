module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.ZeroCutDecomposition

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.TorusDecomposition

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)

def pieceInteriorDiffeomorphOfCountEqZero (h : D.boundary.count = 0)
    (i : Fin D.components.count) :
    letI := Manifold.interiorChartedSpace D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    letI := Manifold.interiorIsManifold D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    D.carrier.pieceInterior (D.components.piece i) ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier := by
  let e := (Diffeomorph.opensOfForallMem (D.carrier.pieceInterior (D.components.piece i))
    (D.mem_pieceInterior_of_count_eq_zero h i)).trans (D.carrierDiffeomorphOfCountEqZero h)
  letI := Manifold.interiorChartedSpace D.carrier.model ∞
    (M := D.carrier.pieceInterior (D.components.piece i))
  letI := Manifold.interiorIsManifold D.carrier.model ∞
    (M := D.carrier.pieceInterior (D.components.piece i))
  exact (Manifold.interiorAtlasDiffeomorph D.carrier.model ∞
    (M := D.carrier.pieceInterior (D.components.piece i))).symm.trans e

theorem pieceInteriorDiffeomorphOfCountEqZero_apply (h : D.boundary.count = 0)
    (i : Fin D.components.count) (x : D.carrier.pieceInterior (D.components.piece i)) :
    D.pieceInteriorDiffeomorphOfCountEqZero h i x = D.carrierDiffeomorphOfCountEqZero h x.val :=
  rfl

def carrierGeometryOfCountEqZero (h : D.boundary.count = 0) (i : Fin D.components.count)
    (g : D.carrier.InteriorGeometry (D.components.piece i)) :
    DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) M.Carrier := by
  letI := Manifold.interiorChartedSpace D.carrier.model ∞
    (M := D.carrier.pieceInterior (D.components.piece i))
  letI := Manifold.interiorIsManifold D.carrier.model ∞
    (M := D.carrier.pieceInterior (D.components.piece i))
  exact DifferentialGeometry.Geometry.GeometricStructure.pullback (I := 𝓡 3) g
    (D.pieceInteriorDiffeomorphOfCountEqZero h i).symm

theorem carrierGeometryOfCountEqZero_model (h : D.boundary.count = 0)
    (i : Fin D.components.count) (g : D.carrier.InteriorGeometry (D.components.piece i)) :
    letI := Manifold.interiorChartedSpace D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    letI := Manifold.interiorIsManifold D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    (D.carrierGeometryOfCountEqZero h i g).model = g.model :=
  rfl

theorem carrierGeometryOfCountEqZero_complete (h : D.boundary.count = 0)
    (i : Fin D.components.count) (g : D.carrier.InteriorGeometry (D.components.piece i)) :
    RiemannianMetricComplete (D.carrierGeometryOfCountEqZero h i g).metric :=
  (D.carrierGeometryOfCountEqZero h i g).complete

theorem carrierGeometryOfCountEqZero_finite_volume (h : D.boundary.count = 0)
    (i : Fin D.components.count) (g : D.carrier.InteriorGeometry (D.components.piece i))
    (hg : letI := Manifold.interiorChartedSpace D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          letI := Manifold.interiorIsManifold D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          g.model = .hyperbolic) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) M.Carrier
      (D.carrierGeometryOfCountEqZero h i g).metric Set.univ < ⊤ :=
  (D.carrierGeometryOfCountEqZero h i g).hyperbolic_finite_volume hg

def geometryOfCountEqZero (h : D.boundary.count = 0)
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) M.Carrier) : D.components.Geometry := by
  intro j
  letI := Manifold.interiorChartedSpace D.carrier.model ∞
    (M := D.carrier.pieceInterior (D.components.piece j))
  letI := Manifold.interiorIsManifold D.carrier.model ∞
    (M := D.carrier.pieceInterior (D.components.piece j))
  exact G.pullback (D.pieceInteriorDiffeomorphOfCountEqZero h j)

end DifferentialGeometry.Topology.TorusDecomposition

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

open DifferentialGeometry.Topology

end DifferentialGeometry.Topology.ThreeManifold
