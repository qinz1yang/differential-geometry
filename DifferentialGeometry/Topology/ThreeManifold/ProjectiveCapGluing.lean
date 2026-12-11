module

public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapTrim
public import DifferentialGeometry.Topology.ThreeManifold.TwoBallCharts
public import DifferentialGeometry.Geometry.Neck.CompactDomain
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderDiagonalSlab
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BooleanAlgebra.Basic
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Topology.Homotopy.LoopModel

namespace DifferentialGeometry.Topology.ThreeManifold

noncomputable def realProjectiveThreePresentation :
    ProjectivePresentation RealProjectiveThreeSpace :=
  let D := realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 4))
  { quotient := realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))
    smooth := D.contMDiff
    onto := realProjectiveSpaceQuotientMap_surjective
    fibers := fun a b => realProjectiveSpaceQuotientMap_eq_iff (x := a) (y := b)
    local_diffeo := fun a => by
      rw [← D.mfderivToContinuousLinearEquiv_coe (by simp) a]
      exact (D.mfderivToContinuousLinearEquiv (by simp) a).bijective }

variable {Z M : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M]

def ProjectivePresentation.map (pr : ProjectivePresentation Z) (e : Z ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ M) :
    ProjectivePresentation M where
  quotient := e ∘ pr.quotient
  smooth := e.contMDiff.comp pr.smooth
  onto := e.surjective.comp pr.onto
  fibers := fun a b => e.injective.eq_iff.trans (pr.fibers a b)
  local_diffeo := by
    intro a
    rw [mfderiv_comp a (e.contMDiff.mdifferentiable (by simp) _)
      (pr.smooth.mdifferentiable (by simp) a)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) (pr.quotient a)).bijective.comp (pr.local_diffeo a)

@[simp] theorem ProjectivePresentation.map_quotient (pr : ProjectivePresentation Z)
    (e : Z ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ M) (a : Sphere 3) :
    (pr.map e).quotient a = e (pr.quotient a) := rfl

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Homotopy.LoopModel


theorem exists_compact_domain_diagonal_slab_with_cap_core_and_collar
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (p : Cylinder) {L R : ℝ} (hp : |p.2| < L) (hLR : L < R) :
    let U := d '' (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-R) R))
    ∃ (K : CompactDomain M) (tube : PartialDiffeomorph CylinderModel ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞),
      K.carrier = d '' (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      Nonempty (CapCore K.carrier) ∧
      d (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) ∈ interior K.carrier ∧
      K.carrier ⊆ interior U ∧
      (∀ q, tube q = d (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        (q.1, L + (R - L) * q.2))) ∧
      univ ×ˢ Icc (0 : ℝ) 1 ⊆ tube.source ∧
      tube '' (univ ×ˢ Icc (0 : ℝ) 1) =
        d '' (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)) ∧
      tube '' (univ ×ˢ ({0} : Set ℝ)) = frontier K.carrier ∧
      tube '' (univ ×ˢ ({1} : Set ℝ)) = frontier U ∧
      K.carrier ∪ tube '' (univ ×ˢ Icc (0 : ℝ) 1) = U ∧
      K.carrier ∩ tube '' (univ ×ˢ Icc (0 : ℝ) 1) = frontier K.carrier ∧
      frontier (tube '' (univ ×ˢ Icc (0 : ℝ) 1)) = frontier K.carrier ∪ frontier U ∧
      Disjoint (frontier K.carrier) (frontier U) := by
  intro U
  have hL : 0 < L := lt_of_le_of_lt (abs_nonneg p.2) hp
  obtain ⟨K,hK,hcore,hpK⟩ := exists_compact_domain_diagonal_slab_with_cap_core_around_point d hL p hp
  obtain ⟨tube,htube,hdom,himage,hin,hout,hunion,hover,hfront,hdisj⟩ :=
    DifferentialGeometry.Geometry.Metric.RicciSoliton.exists_normalized_slab_collar_with_frontier d hL hLR
  refine ⟨K,tube,hK,hcore,hpK,?_⟩
  rw [hK]
  exact ⟨DifferentialGeometry.Geometry.Metric.RicciSoliton.image_slab_subset_interior_of_lt d hLR, htube, hdom, himage, hin, hout,
    hunion, hover, hfront, hdisj⟩


universe u

theorem exists_partial_diffeomorph_with_cap_core_of_punctured_projective_diffeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (ball : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace RealProjectiveThreeSpace ∞)
    (hball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
    (hcenter : ball 0 = realProjectiveThreeSpacePuncture) :
    ∃ F : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel RealProjectiveThreeSpace M ∞,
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
  let G : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel M RealProjectiveThreeSpace ∞ :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (U := O) e.symm.toPartialDiffeomorph rfl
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
  let : IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ Z := Topology.isManifold_ulift ThreeManifold.CapCore.ThreeSpaceModel _
  let lift : RealProjectiveThreeSpace ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel,ThreeManifold.CapCore.ThreeSpaceModel⟯ Z := Topology.uliftDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel _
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

variable {P M : Type*} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem exists_projectivePresentation_of_diagonal_slab_and_exterior_ball
    (d : ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ P)
    (Phi : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel P M ∞) {L : ℝ} (hL : 0 < L)
    (hsource : d '' (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ⊆ Phi.source)
    (G : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞)
    (hG : Metric.closedBall (0 : ThreeSpace) 1 ⊆ G.source)
    (hGo : G '' Metric.ball (0 : ThreeSpace) 1 =
      (Phi '' (d '' (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L))))ᶜ)
:
    ∃ e : RealProjectiveThreeSpace ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ M,
      (∀ z : Cylinder, z ∈ univ ×ˢ Icc (-L) L →
        e (Geometry.cylinderDiagonalQuotientDiffeomorph (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z)).val =
          Phi (d (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z))) ∧
      ∃ pr : ProjectivePresentation M,
        (∀ a : Sphere 3, pr.quotient a = e (realProjectiveSpaceQuotientMap a)) ∧
        ∃ D : ThreeSpace ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace,
          D '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) 1 ∧
          (∀ z ∈ Metric.closedBall (0 : ThreeSpace) 1,
            e (realProjectiveThreeAffineBall L hL.ne' z) = G (D z)) := by
  let E := Geometry.cylinderDiagonalQuotientDiffeomorph
  let ep := E.symm.trans d
  let b := realProjectiveThreeAffineBall L hL.ne'
  have hb2 : Metric.closedBall (0 : ThreeSpace) 2 ⊆ b.source :=
    realProjectiveThreeAffineBall_contains_closedBall L hL.ne'
  have hb1 : Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
    (_root_.Metric.closedBall_subset_closedBall (by norm_num)).trans hb2
  obtain ⟨T, hTsource, hT, _hcore⟩ := exists_partial_diffeomorph_with_cap_core_of_punctured_projective_diffeomorph ep b hb2
    (by rw [realProjectiveThreeAffineBall_apply, realProjectiveThreeAffineBallMap_zero])
  let K := (b '' Metric.ball (0 : ThreeSpace) 1)ᶜ
  have hKT : K ⊆ T.source := by
    intro y hy
    rw [hTsource]
    intro heq
    exact hy ⟨0, by simp, (by rw [realProjectiveThreeAffineBall_apply,
      realProjectiveThreeAffineBallMap_zero]; exact heq.symm)⟩
  have hTimage : T '' K = d '' (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) := by
    rw [show K = (realProjectiveThreeAffineBall L hL.ne' '' Metric.ball (0 : ThreeSpace) 1)ᶜ from rfl,
      realProjectiveThreeAffineBall_complement_eq_slab_image hL, image_image, image_image]
    apply image_congr
    intro z hz
    have hh := hT (E (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z))
    have hproj : (E (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z)).val =
        realProjectiveSpaceQuotientMap
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture z).val := rfl
    rw [hproj] at hh
    change T _ = d (E.symm (E (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z))) at hh
    simpa only [Diffeomorph.symm_apply_apply] using hh
  let Q := T.trans Phi
  let U := Phi '' (d '' (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)))
  have hKQ : K ⊆ Q.source := by
    intro y hy
    exact ⟨hKT hy, hsource (hTimage ▸ mem_image_of_mem T hy)⟩
  have hQU : Q '' K = U := by
    change (Phi ∘ T) '' K = U
    rw [image_comp, hTimage]
  obtain ⟨e, heQ, _heBall, D, hDball, heG, O, hOo, hKO, hOQ, heO⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_of_ball_complement_and_ball b Q G
      hb1 hKQ hG hQU hGo
  refine ⟨e, ?_, realProjectiveThreePresentation.map e, fun _ => rfl, D, hDball, heG⟩
  intro z hz
  have hproj : (E (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z)).val ∈ K := by
    rw [show K = (realProjectiveThreeAffineBall L hL.ne' '' Metric.ball (0 : ThreeSpace) 1)ᶜ from rfl,
      realProjectiveThreeAffineBall_complement_eq_slab_image hL]
    exact ⟨z, hz, rfl⟩
  rw [heQ hproj]
  change Phi (T (E (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z)).val) = _
  rw [hT]
  change Phi (d (E.symm (E (ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z)))) = _
  rw [Diffeomorph.symm_apply_apply]


variable {M Z : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [PreconnectedSpace M]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]

theorem exists_sphere_or_projective_diffeomorph_of_cap_cover
    (p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Z) (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)
    (honto : Function.Surjective p)
    (hfib : ∀ x y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), p x = p y ↔ x = y ∨ (x : (EuclideanSpace ℝ (Fin 4))) = -(y : (EuclideanSpace ℝ (Fin 4))))
    (b : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Z ∞)
    (F : PartialDiffeomorph (𝓡 3) (𝓡 3) Z M ∞)
    (B : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M ∞)
    (hb : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ⊆ b.source)
    (hF : (b '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ ⊆ F.source)
    (hB : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ⊆ B.source)
    (hcover : B '' closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∪ F '' (b '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ = univ) :
    (∃ (e : M ≃ₘ⟮𝓡 3,𝓡 3⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (a : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞),
      a.source = univ ∧
      (∀ z ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, e (B z) = a z) ∧
      ∃ U : Set M, IsOpen U ∧ B '' closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ⊆ U ∧
        U ⊆ (B.symm.trans a).source ∧ EqOn e (B.symm.trans a) U) ∨
    ∃ (e : M ≃ₘ⟮𝓡 3,𝓡 3⟯ Z)
      (G : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Z ∞)
      (D : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3))),
      closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ⊆ G.source ∧
      (G '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ ⊆ F.source ∧
      D '' closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 = closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∧
      (∀ z ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, e (B (D z)) = G z) ∧
      EqOn e.symm F (G '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ ∧
      e '' (B '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) = G '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∧
      F '' (G '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ = (B '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ ∧
      F '' (G '' sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) = B '' sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∧
      ∃ U : Set Z, IsOpen U ∧ (G '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ ⊆ U ∧
        U ⊆ F.source ∧ EqOn e.symm F U := by
  obtain h | h := exists_ball_or_projective_complement_of_cap_cover p hp honto hfib b F B hb hF hB hcover
  · obtain ⟨G,hG,hGo,_,_⟩ := h
    obtain ⟨e,a,c,ha,_,_,heB,D,hD,heG,U,hU,hBU,hUs,hEq⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_sphere_diffeomorph_of_complementary_ball_charts_eqOn_neighborhood
        B G hB hG hGo
    refine Or.inl ⟨e.symm,a,ha,?_,U,hU,hBU,hUs,hEq⟩
    intro z hz
    exact (congrArg e.symm (heB z hz)).symm.trans (e.symm_apply_apply _)
  · obtain ⟨G,hG,hGF,hFo,hFc,hFs⟩ := h
    have hBo : B '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1 = ((B '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)ᶜ)ᶜ := (compl_compl _).symm
    obtain ⟨e,heF,heBall,D,hD,heB,U,hU,hGU,hUF,hEq⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_diffeomorph_of_ball_complement_and_ball G F B
        hG hGF hB hFc hBo
    refine Or.inr ⟨e.symm,G,D,hG,hGF,hD,?_,heF,?_,hFc,hFs,U,hU,hGU,hUF,hEq⟩
    · intro z hz
      exact (congrArg e.symm (heB z hz)).symm.trans (e.symm_apply_apply _)
    · rw [← compl_compl (B '' ball (0 : (EuclideanSpace ℝ (Fin 3))) 1),← heBall,image_image]
      simp only [e.symm_apply_apply,image_id']

end DifferentialGeometry.Topology.ThreeManifold
