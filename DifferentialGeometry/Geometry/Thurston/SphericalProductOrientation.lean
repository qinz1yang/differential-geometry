module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Geometry.Thurston.SphericalProductQuotient
public import DifferentialGeometry.Topology.Manifold.Orientation.TopForm
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Orientation
public import DifferentialGeometry.Topology.Manifold.OpenSphereCylinder
public import DifferentialGeometry.Topology.Manifold.OpenTarget
import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Etale.Weakly
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Product
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Thurston

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "U3" => puncturedSpace (EuclideanSpace ℝ (Fin 3))

def lineDiffeo (b : SphereLine.LineIsometry) : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv := b.toHomeomorph.toEquiv
  contMDiff_toFun := by
    have h : (b : ℝ → ℝ) = fun s => SphereLine.lineSign b * s + b 0 := funext (SphereLine.line_apply b)
    change ContMDiff _ _ _ (b : ℝ → ℝ)
    rw [h]
    exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  contMDiff_invFun := by
    have h : (b.symm : ℝ → ℝ) = fun s => SphereLine.lineSign b.symm * s + b.symm 0 :=
      funext (SphereLine.line_apply b.symm)
    change ContMDiff _ _ _ (b.symm : ℝ → ℝ)
    rw [h]
    exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff

def cylinderActDiffeo (γ : SphereLine.CylinderIsometry) :
    SpatialNeckCylinder ≃ₘ⟮CI, CI⟯ SpatialNeckCylinder :=
  (SphereOrthogonalAction.sphereDiffeo (n := 2) γ.1).prodCongr (lineDiffeo γ.2)

theorem cylinderActDiffeo_apply (γ : SphereLine.CylinderIsometry) (p : SpatialNeckCylinder) :
    cylinderActDiffeo γ p = cylinderAct γ p := rfl

def cylinderBasePoint : SpatialNeckSphere :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    simp only [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

def puncturedCylinderAct (γ : SphereLine.CylinderIsometry) : U3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ U3 :=
  ((sphereProdRealDiffeomorphPunctured (n := 2) cylinderBasePoint).symm.trans
    (cylinderActDiffeo γ)).trans (sphereProdRealDiffeomorphPunctured (n := 2) cylinderBasePoint)

def puncturedCylinderMap (γ : SphereLine.CylinderIsometry) (x : E3) : E3 :=
  Real.exp (γ.2 (Real.log ‖x‖)) • γ.1 (sphereDirection cylinderBasePoint x : E3)

theorem puncturedCylinderAct_coe (γ : SphereLine.CylinderIsometry) (u : U3) :
    (puncturedCylinderAct γ u : E3) = puncturedCylinderMap γ u := rfl

def puncturedCylinderDeriv (γ : SphereLine.CylinderIsometry) (u : U3) : E3 →L[ℝ] E3 :=
  mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (puncturedCylinderAct γ) u

def standardOrientation : Orientation ℝ E3 (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

theorem standardOrientation_eq_general :
    standardOrientation =
      DifferentialGeometry.Topology.Manifold.standardOrientation (0 : E3) := rfl

private instance puncturedSpaceConnected : ConnectedSpace U3 := by
  have h : IsConnected ({0}ᶜ : Set E3) := isConnected_compl_singleton_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank]
    simp) 0
  exact isConnected_iff_connectedSpace.mp h

private theorem det_pos_of_orientation_agreement
    (a c : Orientation ℝ E3 (Fin 3)) (L R D : E3 ≃ₗ[ℝ] E3)
    (hchain : L = D.trans R)
    (hconst : (Orientation.map (Fin 3) L a = c) =
      (Orientation.map (Fin 3) R a = c)) :
    0 < LinearMap.det (D : E3 →ₗ[ℝ] E3) := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  rcases Orientation.eq_or_eq_neg (Orientation.map (Fin 3) D a) a hcard with hpos | hneg
  · exact (Orientation.map_eq_iff_det_pos _ D hcard).mp hpos
  exfalso
  have hmap : Orientation.map (Fin 3) L a = -Orientation.map (Fin 3) R a := by
    rw [hchain, DifferentialGeometry.orientation_map_trans, hneg, Orientation.map_neg]
  generalize Orientation.map (Fin 3) L a = b at hmap hconst
  generalize Orientation.map (Fin 3) R a = d at hmap hconst
  rcases Orientation.eq_or_eq_neg b c hcard with h1 | h1
  · have h2 : d = c := hconst ▸ h1
    rw [hmap, h2] at h1
    exact Module.Ray.ne_neg_self c h1.symm
  · rcases Orientation.eq_or_eq_neg d c hcard with h2 | h2
    · have h3 : b = c := hconst.symm ▸ h2
      rw [h3] at h1
      exact Module.Ray.ne_neg_self c h1
    · rw [hmap, h2] at h1
      exact Module.Ray.ne_neg_self (-c) h1.symm

section Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  (o : ManifoldOrientation (𝓡 3) M 3) {f : SpatialNeckCylinder → M}
  (hf : IsLocalDiffeomorph CI (𝓡 3) ∞ f)

include hf in
theorem det_mfderiv_puncturedCylinderAct_pos (o : ManifoldOrientation (𝓡 3) M 3)
    (γ : SphereLine.CylinderIsometry) (hγ : ∀ p, f (cylinderAct γ p) = f p) (u : U3) :
    0 < LinearMap.det (puncturedCylinderDeriv γ u : E3 →ₗ[ℝ] E3) := by
  let Θ := sphereProdRealDiffeomorphPunctured (n := 2) cylinderBasePoint
  let F : U3 → M := f ∘ Θ.symm
  have hF : IsLocalDiffeomorph 𝓘(ℝ, E3) (𝓡 3) ∞ F :=
    isLocalDiffeomorph_comp hf Θ.symm.isLocalDiffeomorph
  obtain ⟨O, hO⟩ := exists_manifoldOrientation_eq_of_compatibleOrientation 𝓘(ℝ, E3) (n := 3)
    (by simp) (fun x : E3 => standardOrientation)
    (DifferentialGeometry.Manifold.Orientation.isCompatibleOrientation_model standardOrientation)
  let OU := O.restrictOpen U3
  have hOU : ∀ v : U3, OU.orientation v = standardOrientation := fun v => by
    rw [ManifoldOrientation.restrictOpen_orientation, hO]
  let ψ := puncturedCylinderAct γ
  have hFψ : F ∘ ψ = F := funext fun v => by
    change f (Θ.symm (Θ (cylinderActDiffeo γ (Θ.symm v)))) = f (Θ.symm v)
    rw [Θ.symm_apply_apply, cylinderActDiffeo_apply, hγ]
  let ℓ : U3 → (E3 ≃ₗ[ℝ] E3) := fun v =>
    ((hF v).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let oM : M → Orientation ℝ E3 (Fin 3) := fun p => o.orientation p
  let ori : U3 → Orientation ℝ E3 (Fin 3) := fun v => oM (F v)
  have hloc : IsLocallyConstant fun v : U3 =>
      Orientation.map (Fin 3) (ℓ v) standardOrientation = ori v := by
    have h := hF.orientation_agreement_isLocallyConstant OU o
    have heq : (fun v : U3 => Orientation.map (Fin 3) (ℓ v) standardOrientation = ori v) =
        (fun v : U3 => Orientation.map (Fin 3)
          ((hF v).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (OU.orientation v) =
            o.orientation (F v)) := by
      funext v
      rw [hOU v]
      rfl
    rw [heq]
    exact h
  have hconst := hloc.apply_eq_of_preconnectedSpace u (ψ u)
  let D : E3 ≃ₗ[ℝ] E3 := (ψ.mfderivToContinuousLinearEquiv (by simp) u).toLinearEquiv
  have hchain : ℓ u = D.trans (ℓ (ψ u)) := by
    apply LinearEquiv.ext
    intro v
    change mfderiv 𝓘(ℝ, E3) (𝓡 3) F u v =
      mfderiv 𝓘(ℝ, E3) (𝓡 3) F (ψ u) (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) ψ u v)
    rw [← mfderiv_comp_apply u (hF.mdifferentiable (by simp) (ψ u))
      (ψ.mdifferentiable (by simp) u) v, hFψ]
  have hFu : ori (ψ u) = ori u := by
    change oM (F (ψ u)) = oM (F u)
    rw [show F (ψ u) = F u from congrFun hFψ u]
  rw [hFu] at hconst
  exact det_pos_of_orientation_agreement standardOrientation (ori u)
    (ℓ u) (ℓ (ψ u)) D hchain hconst

private def unitPoint : U3 :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    change EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ ({0}ᶜ : Set E3)
    rw [Set.mem_compl_singleton_iff]
    exact fun h => one_ne_zero (congrArg (fun v : E3 => v 0) h)⟩

private theorem unitPoint_norm : ‖(unitPoint : E3)‖ = 1 := by
  change ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1
  simp only [PiLp.norm_single, norm_one]

private theorem unitPoint_ne_zero : (unitPoint : E3) ≠ 0 := unitPoint.2

private theorem mfderiv_puncturedCylinderAct_eq (γ : SphereLine.CylinderIsometry) (u : U3)
    {L : E3 →L[ℝ] E3} (hL : HasFDerivAt (puncturedCylinderMap γ) L (u : E3)) :
    puncturedCylinderDeriv γ u = L := by
  unfold puncturedCylinderDeriv
  rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, E3)) (J := 𝓘(ℝ, E3)) U3]
  have hcomp : (Subtype.val ∘ (puncturedCylinderAct γ : U3 → U3)) =
      puncturedCylinderMap γ ∘ (Subtype.val : U3 → E3) := rfl
  rw [hcomp, mfderiv_comp u hL.differentiableAt.mdifferentiableAt
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, E3)) U3 u).mdifferentiableAt,
    DifferentialGeometry.mfderiv_subtype_val (I := 𝓘(ℝ, E3)) U3 u, mfderiv_eq_fderiv,
    hL.fderiv]
  rfl

private theorem puncturedCylinderMap_of_lineSign_one (γ : SphereLine.CylinderIsometry)
    (hγ : SphereLine.lineSign γ.2 = 1) {x : E3} (hx : x ≠ 0) :
    puncturedCylinderMap γ x = Real.exp (γ.2 0) • γ.1 x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [puncturedCylinderMap, coe_sphereDirection _ hx, SphereLine.line_apply_of_lineSign_one hγ,
    Real.exp_add, Real.exp_log hn, map_smul, smul_smul]
  congr 1
  field_simp

private theorem puncturedCylinderMap_of_lineSign_neg (γ : SphereLine.CylinderIsometry)
    (hγ : SphereLine.lineSign γ.2 = -1) {x : E3} (hx : x ≠ 0) :
    puncturedCylinderMap γ x =
      Real.exp (γ.2 0) • γ.1 (EuclideanGeometry.inversion (0 : E3) 1 x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [puncturedCylinderMap, coe_sphereDirection _ hx, SphereLine.line_apply_of_lineSign_neg hγ,
    Real.exp_sub, Real.exp_log hn, EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub,
    sub_zero, vadd_eq_add, add_zero, map_smul, map_smul, smul_smul, smul_smul]
  congr 1
  field_simp

private theorem det_sq_eq_one (A : E3 ≃ₗᵢ[ℝ] E3) :
    LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) *
      LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hadj : LinearMap.det (LinearMap.adjoint (A.toLinearEquiv : E3 →ₗ[ℝ] E3)) =
      LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis
      (A.toLinearEquiv : E3 →ₗ[ℝ] E3), LinearMap.toMatrix_adjoint b b,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
  have hsymm : LinearMap.adjoint (A.toLinearEquiv : E3 →ₗ[ℝ] E3) =
      (A.symm.toLinearEquiv : E3 →ₗ[ℝ] E3) := A.adjoint_toLinearMap_eq_symm
  have hcomp : (A.symm.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ (A.toLinearEquiv : E3 →ₗ[ℝ] E3) =
      LinearMap.id := by
    ext v
    simp
  calc LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) *
        LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) =
        LinearMap.det (LinearMap.adjoint (A.toLinearEquiv : E3 →ₗ[ℝ] E3)) *
          LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) := by rw [hadj]
    _ = 1 := by rw [hsymm, ← LinearMap.det_comp, hcomp, LinearMap.det_id]

include hf in
theorem det_eq_lineSign_of_comp_eq (o : ManifoldOrientation (𝓡 3) M 3) (γ : SphereLine.CylinderIsometry)
    (hγ : ∀ p, f (cylinderAct γ p) = f p) :
    LinearMap.det (γ.1.toLinearEquiv : E3 →ₗ[ℝ] E3) = SphereLine.lineSign γ.2 := by
  have hmap := det_mfderiv_puncturedCylinderAct_pos hf o γ hγ unitPoint
  have hsq := det_sq_eq_one γ.1
  set d := LinearMap.det (γ.1.toLinearEquiv : E3 →ₗ[ℝ] E3) with hd
  have hne : ∀ᶠ x in nhds (unitPoint : E3), x ≠ 0 :=
    isOpen_compl_singleton.mem_nhds unitPoint_ne_zero
  let A : E3 →L[ℝ] E3 := γ.1.toContinuousLinearEquiv.toContinuousLinearMap
  have hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) = d := rfl
  have hexp : 0 < Real.exp (γ.2 0) := Real.exp_pos _
  rcases SphereLine.lineSign_eq_one_or_neg_one γ.2 with hs | hs
  · have hL : HasFDerivAt (puncturedCylinderMap γ) (Real.exp (γ.2 0) • A) (unitPoint : E3) := by
      refine (A.hasFDerivAt.const_smul (Real.exp (γ.2 0))).congr_of_eventuallyEq ?_
      filter_upwards [hne] with x hx
      exact puncturedCylinderMap_of_lineSign_one γ hs hx
    have hder := mfderiv_puncturedCylinderAct_eq γ unitPoint hL
    have hdet : LinearMap.det (puncturedCylinderDeriv γ unitPoint : E3 →ₗ[ℝ] E3) =
        Real.exp (γ.2 0) ^ 3 * d := by
      rw [hder, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, hA]
      simp
    rw [hdet] at hmap
    rw [hs]
    have hd0 : 0 < d := pos_of_mul_pos_right hmap (by positivity)
    have hd_sq : d ^ 2 = 1 := by simpa [pow_two] using hsq
    rcases sq_eq_one_iff.mp hd_sq with hd | hd
    · exact hd
    · linarith
  · have hL : HasFDerivAt (puncturedCylinderMap γ)
        (Real.exp (γ.2 0) • (A.comp ((1 / dist (unitPoint : E3) 0) ^ 2 •
          ((ℝ ∙ ((unitPoint : E3) - 0))ᗮ.reflection : E3 →L[ℝ] E3)))) (unitPoint : E3) := by
      refine ((A.hasFDerivAt.comp _ (EuclideanGeometry.hasFDerivAt_inversion
        unitPoint_ne_zero)).const_smul (Real.exp (γ.2 0))).congr_of_eventuallyEq ?_
      filter_upwards [hne] with x hx
      exact puncturedCylinderMap_of_lineSign_neg γ hs hx
    have hder := mfderiv_puncturedCylinderAct_eq γ unitPoint hL
    have hrefl : LinearMap.det (((ℝ ∙ ((unitPoint : E3) - 0))ᗮ.reflection : E3 →L[ℝ] E3) :
        E3 →ₗ[ℝ] E3) = -1 := by
      change LinearMap.det (ℝ ∙ ((unitPoint : E3) - 0))ᗮ.reflection.toLinearMap = -1
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simpa using unitPoint_ne_zero)]
      norm_num
    have hdet : LinearMap.det (puncturedCylinderDeriv γ unitPoint : E3 →ₗ[ℝ] E3) =
        -(Real.exp (γ.2 0) ^ 3 * d) := by
      rw [hder, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, hrefl, dist_zero_right,
        unitPoint_norm, hA]
      simp
    rw [hdet] at hmap
    rw [hs]
    have hd0 : d < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ Real.exp (γ.2 0) ^ 3 * d := by positivity
      linarith
    have hd_sq : d ^ 2 = 1 := by simpa [pow_two] using hsq
    rcases sq_eq_one_iff.mp hd_sq with hd | hd
    · linarith
    · exact hd

end Orientation

end DifferentialGeometry.Geometry.Thurston
