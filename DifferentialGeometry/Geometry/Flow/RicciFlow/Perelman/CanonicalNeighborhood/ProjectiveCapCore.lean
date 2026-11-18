module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotientDiffeomorph
public import DifferentialGeometry.Topology.Manifold.ULift
public import DifferentialGeometry.Topology.ProjectiveSpace.AffineThreeBall
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

section
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

theorem exists_partial_diffeomorph_with_cap_core_of_punctured_projective_diffeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮Topology.Manifold.ThreeSpaceModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (ball : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ThreeSpace RealProjectiveThreeSpace ∞)
    (hball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
    (hcenter : ball 0 = realProjectiveThreeSpacePuncture) :
    ∃ F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel RealProjectiveThreeSpace M ∞,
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
  let G : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel M RealProjectiveThreeSpace ∞ :=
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
  let : IsManifold Topology.Manifold.ThreeSpaceModel ∞ Z := Topology.isManifold_ulift Topology.Manifold.ThreeSpaceModel _
  let lift : RealProjectiveThreeSpace ≃ₘ⟮Topology.Manifold.ThreeSpaceModel,Topology.Manifold.ThreeSpaceModel⟯ Z := Topology.uliftDiffeomorph Topology.Manifold.ThreeSpaceModel _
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

end DifferentialGeometry.Geometry.Neck

end

end
