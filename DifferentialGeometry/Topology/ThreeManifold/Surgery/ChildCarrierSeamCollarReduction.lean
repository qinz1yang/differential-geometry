module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierCoreCapCoverFrontier
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierSeamCollarReduction.Defs
public import DifferentialGeometry.Topology.Embedding.Factor
public import DifferentialGeometry.Topology.Embedding.Sphere
public import DifferentialGeometry.Topology.Manifold.SmoothBicollar
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.VanKampen.SmoothCollarRealization
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm

public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

private theorem contMDiff_sphereToThreeBall :
    letI : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall := E.ballSmooth
    ContMDiff (𝓡 2) (𝓡∂ 3) ∞ Topology.Manifold.sphereToThreeBall := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall := E.ballSmooth
  refine (ContMDiff.iff_comp_isImmersion E.ball_induced.isImmersion).mpr ?_
  exact ⟨Topology.Manifold.sphereToThreeBall.continuous,
    (isSmoothEmbedding_coe_sphere (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).contMDiff⟩

private theorem injective_mfderiv_sphereToThreeBall (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall := E.ballSmooth
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) Topology.Manifold.sphereToThreeBall x) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall := E.ballSmooth
  have hinj := ((isSmoothEmbedding_coe_sphere (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).isImmersion.isImmersionAt
    x).mfderiv_injective (by simp)
  have heq : (Subtype.val : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∘ Topology.Manifold.sphereToThreeBall := rfl
  rw [heq, mfderiv_comp x (E.ball_induced.contMDiff.mdifferentiableAt (by simp))
    (E.contMDiff_sphereToThreeBall.mdifferentiableAt (by simp))] at hinj
  exact Function.Injective.of_comp hinj

private theorem capBoundary_isSmoothEmbedding (b : E.trace.tubes.Boundary) :
    IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (E.trace.capping.cap b ∘ Topology.Manifold.sphereToThreeBall) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall := E.ballSmooth
  have hsm : ContMDiff (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (E.trace.capping.cap b ∘ Topology.Manifold.sphereToThreeBall) :=
    (E.cap_smooth b).contMDiff.comp E.contMDiff_sphereToThreeBall
  refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
    (by simp) hsm ?_, ?_⟩
  · intro x
    rw [mfderiv_comp x ((E.cap_smooth b).contMDiff.mdifferentiableAt (by simp))
      (E.contMDiff_sphereToThreeBall.mdifferentiableAt (by simp))]
    exact ((E.cap_smooth b).isImmersion.isImmersionAt _).mfderiv_injective (by simp) |>.comp
      (E.injective_mfderiv_sphereToThreeBall x)
  · apply (E.cap_smooth b).isEmbedding.comp
    apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    exact _root_.Topology.IsEmbedding.subtypeVal

theorem childSeamSphere_isSmoothEmbedding (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) : E.seamSphereSmoothlyEmbedded c b := by
  let thisChart : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).charts
  let thisSmooth : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).smooth
  let inclusion : SmoothCutCapTransition.ChildCarrier c → Q.Carrier ⊕ D.Carrier := fun q => Sum.inl q.1
  have heq : inclusion ∘ E.childSeamSphere c b =
      E.presentation ∘ (E.trace.capping.cap b.1 ∘ Topology.Manifold.sphereToThreeBall) := by
    funext y
    change Sum.inl (E.childSeamSphere c b y).1 =
      E.presentation (E.trace.capping.cap b.1 (Topology.Manifold.sphereToThreeBall y))
    rw [E.presentation_eq]
    exact (congrArg (fun q : SmoothCutCapTransition.ChildCarrier c => (Sum.inl q.1 : Q.Carrier ⊕ D.Carrier))
      (E.childCap_boundary_eq c b y).symm).trans (E.childCapFun_eq c b _).symm
  have hcomp : IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (inclusion ∘ E.childSeamSphere c b) := by
    rw [heq]
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp
      (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ (E.capBoundary_isSmoothEmbedding b.1) E.presentation
  have hsm : ContMDiff (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (E.childSeamSphere c b) := by
    apply (ContMDiff.subtypeVal_comp_iff (Q.componentOpen c) _).mp
    exact contMDiff_of_contMDiff_inl hcomp.contMDiff
  have hi : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ inclusion :=
    ContMDiff.inl.comp (contMDiff_subtype_val (U := Q.componentOpen c))
  exact hcomp.of_comp (by simp) hsm hi

theorem nonempty_smoothTwoSidedCollar_of_seamSphereSmoothlyEmbedded
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c)
    (h : E.seamSphereSmoothlyEmbedded c b) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).charts
    letI : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).smooth
    Nonempty (DifferentialGeometry.Topology.SmoothTwoSidedCollar
      (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.childSeamSphere c b y) := by
  let thisChart : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).charts
  let thisSmooth : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).smooth
  exact DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_smoothSphereEmbedding
    (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.childSeamSphere c b y) h

theorem nonempty_twoSidedCollar_of_seamSphereSmoothlyEmbedded
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c)
    (h : E.seamSphereSmoothlyEmbedded c b) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).charts
    letI : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).smooth
    Nonempty (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar
      fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.childSeamSphere c b y) := by
  let thisChart : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).charts
  let thisSmooth : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).smooth
  obtain ⟨h⟩ := E.nonempty_smoothTwoSidedCollar_of_seamSphereSmoothlyEmbedded c b h
  exact ⟨DifferentialGeometry.Topology.SmoothTwoSidedCollar.toTwoSidedCollar h⟩

theorem nonempty_smoothTwoSidedCollar_childSeamSphere
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).charts
    letI : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).smooth
    Nonempty (DifferentialGeometry.Topology.SmoothTwoSidedCollar
      (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.childSeamSphere c b y) :=
  E.nonempty_smoothTwoSidedCollar_of_seamSphereSmoothlyEmbedded c b
    (E.childSeamSphere_isSmoothEmbedding c b)

theorem nonempty_twoSidedCollar_childSeamSphere
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Nonempty (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar
      fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.childSeamSphere c b y) :=
  E.nonempty_twoSidedCollar_of_seamSphereSmoothlyEmbedded c b
    (E.childSeamSphere_isSmoothEmbedding c b)

theorem seamSphereSmoothlyEmbedded_of_isEmpty_childCapBoundary
    (c : ConnectedComponents Q.Carrier) [IsEmpty (E.ChildCapBoundary c)] :
    ∀ b : E.ChildCapBoundary c, E.seamSphereSmoothlyEmbedded c b :=
  fun b => (IsEmpty.false b).elim

theorem simplyConnectedSpace_childCarrier_of_coreCapCover_V_eq_univ
    (h : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        ∃ d : E.ChildCarrierCoreCapCover c, d.V = univ)
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (SmoothCutCapTransition.ChildCarrier c) := by
  obtain ⟨d, hd⟩ := h c inferInstance
  exact E.simplyConnectedSpace_childCarrier_of_cover_univ_V c d hd

theorem childCoreCapCoverExists_of_childCoreCapCover_and_seamCollarFrontier
    (hfrontier : ∀ (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c),
      E.seamSphereSmoothlyEmbedded c b)
    (hassembly : E.childCoreCapCover) :
    E.childCoreCapCoverExists := by
  intro c hpar
  exact hassembly c hpar fun b =>
    E.nonempty_twoSidedCollar_of_seamSphereSmoothlyEmbedded c b (hfrontier c b)

theorem childCoreCapCoverExists_of_childCoreCapCover
    (hassembly : E.childCoreCapCover) : E.childCoreCapCoverExists := by
  intro c hpar
  exact hassembly c hpar (E.nonempty_twoSidedCollar_childSeamSphere c)



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
