module

public import DifferentialGeometry.Geometry.Curvature.ProjectiveSpace
public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Neck.ProjectivePresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.PoincareStandardControl
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardComponentwise
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactCanonicalCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedModelGeometry
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier

public section

open DifferentialGeometry.Geometry.Curvature (diffeomorphOfPartialDiffeomorphUniv)

noncomputable section

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped EuclideanSpace

theorem admitsConstantPositiveSectionalCurvature_of_positiveComponent
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (R : Neck.PositiveComponent (M := M.Carrier) Set.univ) :
    admitsConstantPositiveSectionalCurvature (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M.Carrier) := by
  cases R with
  | sphere F hs ht =>
    exact DifferentialGeometry.Geometry.Curvature.admitsConstantPositiveSectionalCurvature_of_positiveComponent_sphere M hs ht
  | projective Z presentation F hs ht =>
    obtain ⟨e, he⟩ := presentation.exists_realProjectiveThree_diffeomorph
    let d := e.trans (diffeomorphOfPartialDiffeomorphUniv F hs ht)
    exact ⟨DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundProjectiveMetric d.symm,
      constantPositiveSectionalCurvatureMetric_pullback roundProjectiveMetric
        constantPositiveSectionalCurvatureMetric_roundProjectiveMetric d.symm⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.poincareStandardDiscarded_of_componentwisePositiveOrRoundComponent
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (h : ∀ C : ConnectedComponents E.discarded.Carrier,
      Nonempty (Neck.PositiveComponent
        (M := (E.discarded.toClosedOrientedManifold.component C).Carrier) Set.univ) ∨
      ∃ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (M := (E.discarded.toClosedOrientedManifold.component C).Carrier))
        (ε : ℝ) (x : (E.discarded.toClosedOrientedManifold.component C).Carrier) (t : ℝ),
        Nonempty (RoundComponent S ε x t Set.univ)) : E.poincareStandardDiscarded := by
  apply EventData.MetricCutCapEvent.poincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct
    E
  intro C
  refine ⟨[E.discarded.toClosedOrientedManifold.component C], ?_,
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
  intro F hF
  rw [List.mem_singleton] at hF
  subst F
  apply Or.inl
  rcases h C with hpositive | hround
  · obtain ⟨R⟩ := hpositive
    exact admitsConstantPositiveSectionalCurvature_of_positiveComponent _ R
  · obtain ⟨S, ε, x, t, ⟨R⟩⟩ := hround
    exact admitsConstantPositiveSectionalCurvature_of_roundComponent _ R

open Set in
theorem isPoincareStandard_of_ball_cap_cover
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {K : Set M.Carrier} (B : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M.Carrier ∞)
    (hB : Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ⊆ B.source)
    (cap : ThreeManifold.CapCore K)
    (hcover : B '' Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ∪ K = univ) :
    isPoincareStandard M.Carrier := by
  obtain ⟨W⟩ := SphericalCapping.nonempty_positiveComponent_of_ball_cap_cover B hB cap hcover
  exact isPoincareStandard_of_standard_factor M
    (DifferentialGeometry.Geometry.Metric.isStandardFactor_of_admitsConstantPositiveSectionalCurvature (M := M)
      (admitsConstantPositiveSectionalCurvature_of_positiveComponent M W))

end DifferentialGeometry.RicciFlow.Surgery.Contract
