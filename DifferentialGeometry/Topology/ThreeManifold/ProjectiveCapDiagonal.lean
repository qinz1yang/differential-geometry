module

public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotientDiffeomorph
public import DifferentialGeometry.Topology.Manifold.ULift
public import DifferentialGeometry.Topology.ProjectiveSpace.AffineThreeBall
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.ProjectiveSpace.PuncturedThree
public import DifferentialGeometry.Topology.ProjectiveSpace.Real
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

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem exists_partial_diffeomorph_with_cap_core_of_punctured_projective_diffeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮Topology.Manifold.ThreeSpaceModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (ball : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ThreeSpace RealProjectiveThreeSpace ∞)
    (hball : _root_.Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
    (hcenter : ball 0 = realProjectiveThreeSpacePuncture) :
    ∃ F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel RealProjectiveThreeSpace M ∞,
      F.source = {q | q ≠ realProjectiveThreeSpacePuncture} ∧
      (∀ q : PuncturedRealProjectiveThreeSpace, F q.val = e q) ∧
      Nonempty (CapCore (F '' (ball '' _root_.Metric.ball (0 : ThreeSpace) 1)ᶜ)) := by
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
  let K := (ball '' _root_.Metric.ball (0 : ThreeSpace) 1)ᶜ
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
  let pr0 : ProjectivePresentation RealProjectiveThreeSpace :=
    let D := realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 4))
    { quotient := realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))
      smooth := D.contMDiff
      onto := realProjectiveSpaceQuotientMap_surjective
      fibers := fun a b => realProjectiveSpaceQuotientMap_eq_iff (x := a) (y := b)
      local_diffeo := fun a => by
        rw [← D.mfderivToContinuousLinearEquiv_coe (by simp) a]
        exact (D.mfderivToContinuousLinearEquiv (by simp) a).bijective }
  let pr : ProjectivePresentation Z :=
    { quotient := fun x => lift (pr0.quotient x)
      smooth := lift.contMDiff.comp pr0.smooth
      onto := lift.surjective.comp pr0.onto
      fibers := fun a b => (lift.injective.eq_iff).trans (pr0.fibers a b)
      local_diffeo := by
        intro x
        have hl := lift.isLocalDiffeomorph
        have hq := realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
        exact ((isLocalDiffeomorph_comp hl hq).mfderivToContinuousLinearEquiv (by simp) x).bijective }
  have hb : _root_.Metric.closedBall (0 : ThreeSpace) 2 ⊆ bp.source := by
    intro x hx
    exact ⟨hball hx, mem_univ _⟩
  have hbimage : bp '' _root_.Metric.ball (0 : ThreeSpace) 1 =
      lift '' (ball '' _root_.Metric.ball (0 : ThreeSpace) 1) := by
    rw [Set.image_image]
    rfl
  have hc : (bp '' _root_.Metric.ball (0 : ThreeSpace) 1)ᶜ = lift '' K := by
    rw [hbimage]
    change (lift.toHomeomorph '' (ball '' _root_.Metric.ball (0 : ThreeSpace) 1))ᶜ =
      lift.toHomeomorph '' K
    rw [lift.toHomeomorph.image_compl]
  have hcontains : (bp '' _root_.Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ fp.source := by
    rw [hc]
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change lift.symm (lift q) ∈ F.source
    rw [Diffeomorph.symm_apply_apply]
    exact hK hq
  have heq : fp '' (bp '' _root_.Metric.ball (0 : ThreeSpace) 1)ᶜ = F '' K := by
    rw [hc, Set.image_image]
    congr 1
  exact ⟨F,hFsource,hFe,⟨CapCore.projective Z pr bp hb fp hcontains heq⟩⟩


theorem nonempty_cap_core_diagonal_slab
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    {L : ℝ} (hL : 0 < L) :
    Nonempty (CapCore (d '' (Geometry.cylinderDiagonalQuotientMap ''
      (univ ×ˢ Icc (-L) L)))) := by
  let E := Geometry.cylinderDiagonalQuotientDiffeomorph
  let e := E.symm.trans d
  obtain ⟨F,hFsource,hFe,hcore⟩ := exists_partial_diffeomorph_with_cap_core_of_punctured_projective_diffeomorph e
    (realProjectiveThreeAffineBall L hL.ne')
    (realProjectiveThreeAffineBall_contains_closedBall L hL.ne')
    (by rw [realProjectiveThreeAffineBall_apply, realProjectiveThreeAffineBallMap_zero])
  have heq : F '' (realProjectiveThreeAffineBall L hL.ne' ''
      _root_.Metric.ball (0 : ThreeSpace) 1)ᶜ =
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

end DifferentialGeometry.Topology.ThreeManifold
