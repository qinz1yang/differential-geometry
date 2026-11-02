import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.Variation.Field.ChartConstruction
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Coordinates.RadialPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotientDiffeomorph
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialCompleteness
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
import DifferentialGeometry.Topology.Manifold.ULift
import DifferentialGeometry.Topology.ProjectiveSpace.AffineThreeBall
import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
import DifferentialGeometry.Topology.ProjectiveSpace.PuncturedThreeManifold
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

section
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem capCore_of_puncturedProjectiveDiffeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮ThreeSpaceModel, ThreeSpaceModel⟯ M)
    (ball : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace RealProjectiveThreeSpace ∞)
    (hball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
    (hcenter : ball 0 = realProjectiveThreeSpacePuncture) :
    ∃ F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel RealProjectiveThreeSpace M ∞,
      F.source = {q | q ≠ realProjectiveThreeSpacePuncture} ∧
      (∀ q : PuncturedRealProjectiveThreeSpace, F q.val = e q) ∧
      Nonempty (CapCore (F '' (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ)) := by
  let O : TopologicalSpace.Opens RealProjectiveThreeSpace :=
    ⟨{q | q ≠ realProjectiveThreeSpacePuncture}, isOpen_compl_singleton⟩
  let : Nonempty O := by
    let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    let y := twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture (z,0)
    exact ⟨⟨realProjectiveSpaceQuotientMap y.val,y.property⟩⟩
  let G : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel M RealProjectiveThreeSpace ∞ :=
    PartialDiffeomorph.liftTargetOpen (U := O) e.symm.toPartialDiffeomorph rfl
  let F := G.symm
  have hFsource : F.source = {q | q ≠ realProjectiveThreeSpacePuncture} := rfl
  have hFe (q : PuncturedRealProjectiveThreeSpace) : F q.val = e q := by
    have heq : G (e q) = q := by
      change ((e.symm (e q) : PuncturedRealProjectiveThreeSpace) : RealProjectiveThreeSpace) = q.val
      simp
    change G.toPartialEquiv.invFun q.val = e q
    rw [← heq]
    exact G.left_inv' (show e q ∈ G.source from mem_univ _)
  let K := (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ
  have hK : K ⊆ F.source := by
    intro q hq
    change q ≠ realProjectiveThreeSpacePuncture
    intro heq
    exact hq ⟨0, by simp, hcenter.trans heq.symm⟩
  let Z := ULift.{u} RealProjectiveThreeSpace
  let : ChartedSpace ThreeSpace Z := Topology.uliftChartedSpace _ _
  let : IsManifold ThreeSpaceModel ∞ Z := Topology.isManifold_ulift ThreeSpaceModel _
  let lift : RealProjectiveThreeSpace ≃ₘ⟮ThreeSpaceModel,ThreeSpaceModel⟯ Z := Topology.uliftDiffeomorph ThreeSpaceModel _
  let bp := ball.trans lift.toPartialDiffeomorph
  let fp := lift.symm.toPartialDiffeomorph.trans F
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let pr : ProjectivePresentation Z :=
    { quotient := fun x => lift (realProjectiveThreePresentation.quotient x)
      smooth := lift.contMDiff.comp realProjectiveThreePresentation.smooth
      onto := lift.surjective.comp realProjectiveThreePresentation.onto
      fibers := fun a b => (lift.injective.eq_iff).trans (realProjectiveThreePresentation.fibers a b)
      local_diffeo := by
        intro x
        have hl := lift.isLocalDiffeomorph
        have hq := realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
        exact ((isLocalDiffeomorph_comp hl hq).mfderivToContinuousLinearEquiv (by simp) x).bijective }
  have hb : Metric.closedBall (0 : ThreeSpace) 2 ⊆ bp.source := by
    intro x hx
    exact ⟨hball hx, mem_univ _⟩
  have hbimage : bp '' Metric.ball (0 : ThreeSpace) 1 =
      lift '' (ball '' Metric.ball (0 : ThreeSpace) 1) := by
    rw [Set.image_image]
    rfl
  have hc : (bp '' Metric.ball (0 : ThreeSpace) 1)ᶜ = lift '' K := by
    rw [hbimage]
    change (lift.toHomeomorph '' (ball '' Metric.ball (0 : ThreeSpace) 1))ᶜ =
      lift.toHomeomorph '' K
    rw [lift.toHomeomorph.image_compl]
  have hcontains : (bp '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ fp.source := by
    rw [hc]
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change lift.symm (lift q) ∈ F.source
    rw [Diffeomorph.symm_apply_apply]
    exact hK hq
  have heq : fp '' (bp '' Metric.ball (0 : ThreeSpace) 1)ᶜ = F '' K := by
    rw [hc, Set.image_image]
    congr 1
  exact ⟨F,hFsource,hFe,⟨CapCore.projective Z pr bp hb fp hcontains heq⟩⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end

section
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem capCore_diagonalSlab
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, ThreeSpaceModel⟯ M)
    {L : ℝ} (hL : 0 < L) :
    Nonempty (CapCore (d '' (Geometry.cylinderDiagonalQuotientMap ''
      (univ ×ˢ Icc (-L) L)))) := by
  let E := Geometry.cylinderDiagonalQuotientDiffeomorph
  let e := E.symm.trans d
  obtain ⟨F,hFsource,hFe,hcore⟩ := capCore_of_puncturedProjectiveDiffeomorph e
    (realProjectiveThreeAffineBall L hL.ne')
    (realProjectiveThreeAffineBall_contains_closedBall L hL.ne')
    (by rw [realProjectiveThreeAffineBall_apply, realProjectiveThreeAffineBallMap_zero])
  have heq : F '' (realProjectiveThreeAffineBall L hL.ne' ''
      Metric.ball (0 : ThreeSpace) 1)ᶜ =
      d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) := by
    rw [realProjectiveThreeAffineBall_complement_eq_slab_image hL, Set.image_image,
      Set.image_image]
    apply Set.image_congr
    intro p hp
    have hh := hFe (E (Geometry.cylinderDiagonalQuotientMap p))
    have hproj : (E (Geometry.cylinderDiagonalQuotientMap p)).val =
        realProjectiveSpaceQuotientMap
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).val := rfl
    rw [hproj] at hh
    change F _ = d (E.symm (E (Geometry.cylinderDiagonalQuotientMap p))) at hh
    simpa only [Diffeomorph.symm_apply_apply] using hh
  rw [heq] at hcore
  exact hcore

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
