import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateDecomposition
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.RouteWLateSequenceC11R
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12Enhanced
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

theorem geometrization_certificate (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (GeometrizationCertificate M) := by
  obtain ⟨g⟩ := Geometry.nonempty_smoothRiemannianMetric_of_compact (𝓡 3) (M := M.Carrier)
  exact DifferentialGeometry.RicciFlow.LongTime.geometrizes_of_metric_C11R
    DifferentialGeometry.RicciFlow.LongTime.exists_surgery_with_decaying_accuracy_enhanced M g

theorem _root_.DifferentialGeometry.Topology.geometrization_conjecture (M : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ factors : List (ConnectedClosedOrientedManifold.{u} 3),
      factors ≠ [] ∧
      (∀ P ∈ factors, IsPrime P) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
      ∀ P ∈ factors, ∃ D : DifferentialGeometry.Topology.TorusDecomposition P,
        let T := D.reconstructionAtlas.torusInPrime D.reconstruction
        (∀ i, ContMDiff torusModel (𝓡 3) ∞ (T i) ∧ _root_.Topology.IsEmbedding (T i)) ∧
        Pairwise (fun i j => Disjoint (Set.range (T i)) (Set.range (T j))) ∧
        (∀ i x, Function.Injective (FundamentalGroup.map (T i) x)) ∧
        ∀ j : Fin D.components.count,
          let := Manifold.interiorChartedSpace D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece j))
          let := Manifold.interiorIsManifold D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece j))
          ∃ (k : DifferentialGeometry.Geometry.ThurstonModel)
            (g : SmoothRiemannianMetric (𝓡 3)
              (D.carrier.pieceInterior (D.components.piece j))),
            RiemannianMetricComplete g ∧ DifferentialGeometry.Geometry.HasThurstonAtlas g k ∧
              (k = .hyperbolic → Integral.Measure.riemannianVolumeMeasure (𝓡 3)
                (D.carrier.pieceInterior (D.components.piece j)) g Set.univ < ⊤) := by
  obtain ⟨C⟩ := geometrization_certificate M
  refine ⟨C.primeData.factors, C.primeData.factors_nonempty, C.primeData.prime,
    ⟨C.primeData.reconstruction⟩, ?_⟩
  intro P hP
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hP
  subst P
  let G := C.geometricFactors i
  let D : DifferentialGeometry.Topology.TorusDecomposition (C.primeData.factors.get i) :=
    { carrier := G.carrier
      components := G.components
      boundary := G.boundary
      reconstructionAtlas := G.assembly
      reconstruction := G.reconstruction
      leftPiece := G.leftPiece
      rightPiece := G.rightPiece
      left_owned := G.left_owned
      right_owned := G.right_owned }
  refine ⟨D, ?_, ?_, G.incompressible, ?_⟩
  · intro j
    exact ⟨G.assembly.torusInPrime_smooth G.reconstruction j,
      G.assembly.torusInPrime_isEmbedding G.reconstruction j⟩
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, h⟩
    have h' : G.boundary.torusMap k b = G.boundary.torusMap j a :=
      G.reconstruction.val.injective h
    exact (Set.disjoint_left.mp (G.boundary.torusMap_pairwise_disjoint hjk))
      ⟨a, rfl⟩ ⟨b, h'⟩
  · intro j
    let := Manifold.interiorChartedSpace D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece j))
    let := Manifold.interiorIsManifold D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece j))
    let g := G.geometry j
    exact ⟨g.model, g.metric, g.complete, g.atlas, g.hyperbolic_finite_volume⟩

theorem geometrization_conjecture : GeometrizationConjecture.{u} :=
  geometrization_certificate

theorem smooth_geometrization_conjecture : SmoothGeometrizationConjecture.{u} :=
  geometrizationConjecture_iff_smooth.mp geometrization_conjecture

end DifferentialGeometry.Topology.ThreeManifold
