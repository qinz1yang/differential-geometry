module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreMarkedRestoration
public import DifferentialGeometry.Topology.Manifold.ClosedOrientedProperties
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.TorusPairing
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def markedRestorationFill
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (S : CompactCarrier.{u}) (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ε : Bool) (y : S.Carrier) : M.Carrier :=
  regularFibreRestorationFill M φ ((markedRestorationSolidMap S g ε).symm y)

theorem markedRestorationSolidMap_collar (S : CompactCarrier.{u})
    (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (ε : Bool)
    (p : Torus × EuclideanHalfSpace 1) :
    markedRestorationSolidMap S g ε (solidCollar.{u} 1 p) =
      (markedSolidBoundary S g ψ).collar 0 (markedRestorationMatching ψ ε p.1, p.2) := by
  rw [markedSolidBoundary_collar]
  cases ε
  · change g (solidCollar.{u} 1 p) = g (solidCollar.{u} 1 (ψ.symm (ψ p.1), p.2))
    rw [ψ.symm_apply_apply]
  · change g (boundedPlugSolidReflection (solidCollar.{u} 1 p)) =
      g (solidCollar.{u} 1 (ψ.symm (boundaryPortMarkedReflection ψ (ψ p.1)), p.2))
    rw [boundedPlugSolidReflection_collar, boundaryPortMarkedReflection_apply,
      ψ.symm_apply_apply, ψ.symm_apply_apply]

theorem markedRestorationFill_smooth
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
    (S : CompactCarrier.{u}) (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier) (ε : Bool) :
    ContMDiff S.model (𝓡 3) ∞ (markedRestorationFill M φ S g ε) :=
  (regularFibreRestorationFill_smooth M φ h3).comp
    (markedRestorationSolidMap S g ε).symm.contMDiff

theorem markedRestorationFill_mfderiv_bijective
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
    (S : CompactCarrier.{u}) (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ε : Bool) (y : S.Carrier) :
    Bijective (mfderiv S.model (𝓡 3) (markedRestorationFill M φ S g ε) y) := by
  change Bijective (mfderiv S.model (𝓡 3)
    (regularFibreRestorationFill M φ ∘ (markedRestorationSolidMap S g ε).symm) y)
  rw [mfderiv_comp y
    ((regularFibreRestorationFill_smooth M φ h3).mdifferentiableAt (by simp))
    ((markedRestorationSolidMap S g ε).symm.contMDiff.mdifferentiableAt (by simp))]
  exact (regularFibreRestorationFill_bijective_mfderiv M φ h3 _).comp
    ((markedRestorationSolidMap S g ε).symm.mfderivToContinuousLinearEquiv (by simp) y).bijective

private theorem markedOrientation_comp_inverse {E F H : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]
    (L : E ≃ₗ[ℝ] F) (R : F ≃ₗ[ℝ] H)
    (o : Orientation ℝ F (Fin 3)) (o' : Orientation ℝ H (Fin 3))
    (ho : Orientation.map (Fin 3) R o = o') :
    Orientation.map (Fin 3) (L.trans R).symm o' = Orientation.map (Fin 3) L.symm o := by
  rw [LinearEquiv.trans_symm, DifferentialGeometry.orientation_map_trans, ← ho]
  congr 1
  exact (Orientation.map (Fin 3) R).symm_apply_apply o

private theorem markedNative_reversing
    (K S : CompactCarrier.{u}) (hK : K.kind = .withBoundary) (hS : S.kind = .withBoundary)
    [Nonempty K.Carrier] [Nonempty S.Carrier]
    (l : PartialDiffeomorph halfCollarModel K.model
      (Torus × EuclideanHalfSpace 1) K.Carrier ∞)
    (r : PartialDiffeomorph halfCollarModel S.model
      (Torus × EuclideanHalfSpace 1) S.Carrier ∞)
    (hl : l.source = halfCollarSource) (hr : r.source = halfCollarSource)
    (hrev : ReversesBoundaryOrientation (withBoundarySum K S hK hS)
      (l.trans (withBoundarySumLeft K S hK hS))
      (r.trans (withBoundarySumRight K S hK hS))) (t : Torus) :
    Orientation.map (Fin 3)
      (carrierSurgeryPatchTangentEquiv l (hl.symm ▸ zero_mem_halfCollarSource t)).symm
      (K.orientation.orientation (l (t, halfZero))) =
    -Orientation.map (Fin 3)
      (carrierSurgeryPatchTangentEquiv r (hr.symm ▸ zero_mem_halfCollarSource t)).symm
      (S.orientation.orientation (r (t, halfZero))) := by
  let p := (t, halfZero)
  obtain ⟨L, R, hL, hR, hO⟩ := hrev t
  obtain ⟨A, hA, hAo⟩ := withBoundarySumLeft_positive K S hK hS (l p)
  obtain ⟨B, hB, hBo⟩ := withBoundarySumRight_positive K S hK hS (r p)
  let L0 : TangentSpace halfCollarModel p ≃ₗ[ℝ] TangentSpace K.model (l p) :=
    carrierSurgeryPatchTangentEquiv l (hl.symm ▸ zero_mem_halfCollarSource t)
  let R0 : TangentSpace halfCollarModel p ≃ₗ[ℝ] TangentSpace S.model (r p) :=
    carrierSurgeryPatchTangentEquiv r (hr.symm ▸ zero_mem_halfCollarSource t)
  have hEL : L = L0.trans A := by
    apply LinearEquiv.ext
    intro v
    have hd := mfderiv_comp_apply p
      ((withBoundarySumLeft K S hK hS).mdifferentiableAt (by simp)
        ((withBoundarySumLeft_source K S hK hS).symm ▸ mem_univ _))
      (l.mdifferentiableAt (by simp) (hl.symm ▸ zero_mem_halfCollarSource t)) v
    exact (hL v).trans (hd.trans (hA (L0 v)).symm)
  have hER : R = R0.trans B := by
    apply LinearEquiv.ext
    intro v
    have hd := mfderiv_comp_apply p
      ((withBoundarySumRight K S hK hS).mdifferentiableAt (by simp)
        ((withBoundarySumRight_source K S hK hS).symm ▸ mem_univ _))
      (r.mdifferentiableAt (by simp) (hr.symm ▸ zero_mem_halfCollarSource t)) v
    exact (hR v).trans (hd.trans (hB (R0 v)).symm)
  have hOL := markedOrientation_comp_inverse L0 A _ _ hAo
  have hOR := markedOrientation_comp_inverse R0 B _ _ hBo
  rw [hEL, hER] at hO
  let O : Type _ := Orientation ℝ (TangentSpace halfCollarModel p) (Fin 3)
  exact hOL.symm.trans (hO.trans (congrArg (fun o : O => -o) hOR))

theorem markedRestorationFill_positive
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
    (K S : CompactCarrier.{u})
    (hK : K.kind = .withBoundary) (hS : S.kind = .withBoundary)
    [Nonempty K.Carrier] [Nonempty S.Carrier]
    (ι : K.Carrier → M.Carrier) (Γ : Geometrization.GraphPresentation.BoundaryTori K 1)
    (hι : ContMDiff K.model (𝓡 3) ∞ ι)
    (hΓ : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
      ι (Γ.collar 0 p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
    (hO : ∀ x, ∃ H : TangentSpace K.model x ≃L[ℝ] TangentSpace (𝓡 3) (ι x),
      H.toContinuousLinearMap = mfderiv K.model (𝓡 3) ι x ∧
      Orientation.map (Fin 3) H.toLinearEquiv (K.orientation.orientation x) =
        M.orientation.orientation (ι x))
    (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (ε : Bool)
    (hrev : ReversesBoundaryOrientation (withBoundarySum K S hK hS)
      (boundaryPortLeftCollar K S hK hS Γ)
      (fun p => boundaryPortRightCollar K S hK hS (markedSolidBoundary S g ψ) 0
        (markedRestorationMatching ψ ε p.1, p.2))) :
    ∀ y, ∃ H : TangentSpace S.model y ≃L[ℝ]
        TangentSpace (𝓡 3) (markedRestorationFill M φ S g ε y),
      H.toContinuousLinearMap = mfderiv S.model (𝓡 3) (markedRestorationFill M φ S g ε) y ∧
      Orientation.map (Fin 3) H.toLinearEquiv (S.orientation.orientation y) =
        M.orientation.orientation (markedRestorationFill M φ S g ε y) := by
  intro y
  let gε := markedRestorationSolidMap S g ε
  let c : PartialDiffeomorph halfCollarModel S.model
      (Torus × EuclideanHalfSpace 1) S.Carrier ∞ :=
    (solidCollar.{u} 1).trans gε.toPartialDiffeomorph
  have hc : c.source = halfCollarSource := by
    ext p
    change (p ∈ halfCollarSource ∧ solidCollar.{u} 1 p ∈ univ) ↔ p ∈ halfCollarSource
    simp
  have he : (fun p => boundaryPortRightCollar K S hK hS (markedSolidBoundary S g ψ) 0
      (markedRestorationMatching ψ ε p.1, p.2)) =
      (c.trans (withBoundarySumRight K S hK hS) :
        Torus × EuclideanHalfSpace 1 → (withBoundarySum K S hK hS).Carrier) := by
    funext p
    change (withBoundarySumRight K S hK hS)
      ((markedSolidBoundary S g ψ).collar 0 (markedRestorationMatching ψ ε p.1, p.2)) =
      (withBoundarySumRight K S hK hS) (gε (solidCollar.{u} 1 p))
    rw [← markedRestorationSolidMap_collar S g ψ ε p]
  rw [he] at hrev
  let F := markedRestorationFill M φ S g ε
  have hFs : ContMDiff S.model (𝓡 3) ∞ F := markedRestorationFill_smooth M φ h3 S g ε
  have hFb : ∀ x, Bijective (mfderiv S.model (𝓡 3) F x) :=
    markedRestorationFill_mfderiv_bijective M φ h3 S g ε
  have hFcollar : ∀ q ∈ halfCollarSource,
      F (c q) = regularFibreRestorationSignedTube M φ (surgeryHalfSignedCoordinate (-1) q) := by
    intro q hq
    change regularFibreRestorationFill M φ (gε.symm (gε (solidCollar.{u} 1 q))) = _
    rw [gε.symm_apply_apply, regularFibreRestorationFill_collar M φ hq,
      regularFibreRestorationSignedTube_apply]
    change φ (ULift.up ((1 - q.2.val 0 / 2) • (q.1.1 : ℂ)), q.1.2) =
      φ (ULift.up ((1 + (-1 * q.2.val 0) / 2) • (q.1.1 : ℂ)), q.1.2)
    exact congrArg (fun a : ℝ => φ (ULift.up (a • (q.1.1 : ℂ)), q.1.2))
      (by simp only [neg_one_mul, neg_div, sub_eq_add_neg])
  obtain ⟨OF, hOF⟩ := exists_manifoldOrientation_pullback S.model (𝓡 3) (by simp)
    F hFs hFb M.orientation
  let p : Torus × EuclideanHalfSpace 1 := (DehnFilling.torusBase, halfZero)
  let L : TangentSpace halfCollarModel p ≃ₗ[ℝ] TangentSpace K.model (Γ.collar 0 p) :=
    carrierSurgeryPatchTangentEquiv (Γ.collar 0)
      ((Γ.source_eq 0).symm ▸ zero_mem_halfCollarSource DehnFilling.torusBase)
  let R : TangentSpace halfCollarModel p ≃ₗ[ℝ] TangentSpace S.model (c p) :=
    carrierSurgeryPatchTangentEquiv c (hc.symm ▸ zero_mem_halfCollarSource DehnFilling.torusBase)
  obtain ⟨H, hH, hHO⟩ := hO (Γ.collar 0 p)
  let J := differentialEquivOfBijective S.model (𝓡 3) F hFb (c p)
  have hp : (DehnFilling.torusBase, (0 : ℝ)) ∈ (regularFibreRestorationSignedTube M φ).source := by
    rw [regularFibreRestorationSignedTube_source M φ h3]
    change -1 < (0 : ℝ) ∧ (0 : ℝ) < 1
    norm_num
  let A : TangentSpace signedCollarModel (DehnFilling.torusBase, (0 : ℝ)) ≃ₗ[ℝ]
      TangentSpace (𝓡 3) (ι (Γ.collar 0 p)) :=
    carrierSurgeryPatchTangentEquiv (regularFibreRestorationSignedTube M φ) hp
  let B := surgeryHalfSignedTangent 1 (by norm_num) p
  have hKcollar : ∀ q ∈ halfCollarSource,
      ι (Γ.collar 0 q) =
        regularFibreRestorationSignedTube M φ (surgeryHalfSignedCoordinate 1 q) := by
    intro q hq
    rw [hΓ q hq, regularFibreRestorationSignedTube_apply]
    change φ (ULift.up ((1 + q.2.val 0 / 2) • (q.1.1 : ℂ)), q.1.2) =
      φ (ULift.up ((1 + (1 * q.2.val 0) / 2) • (q.1.1 : ℂ)), q.1.2)
    rw [one_mul]
  have hL : L.trans H.toLinearEquiv = B.trans A := by
    have hd := restorationCollar_derivative M φ h3 (Γ.collar 0) (Γ.source_eq 0) ι
      hι 1 hKcollar DehnFilling.torusBase
    apply LinearEquiv.ext
    intro v
    change H.toContinuousLinearMap (L v) = A (B v)
    rw [hH]
    exact congrArg (fun E => E v) hd
  have hR : R.trans J.toLinearEquiv =
      (B.trans surgerySignedNormalReflection).trans A := by
    have hd := restorationCollar_derivative M φ h3 c hc F hFs (-1) hFcollar DehnFilling.torusBase
    have heR : R.trans J.toLinearEquiv =
        (surgeryHalfSignedTangent (-1) (by norm_num) p).trans A := by
      apply LinearEquiv.ext
      intro v
      exact congrArg (fun E => E v) hd
    exact heR.trans (congrArg (fun E => E.trans A) (surgeryHalfSignedTangent_negative p))
  have hpoint : F (c p) = ι (Γ.collar 0 p) := by
    rw [hFcollar p (zero_mem_halfCollarSource DehnFilling.torusBase),
      hKcollar p (zero_mem_halfCollarSource DehnFilling.torusBase)]
    apply congrArg (regularFibreRestorationSignedTube M φ)
    change (DehnFilling.torusBase, (-1 : ℝ) * 0) = (DehnFilling.torusBase, (1 : ℝ) * 0)
    simp
  have hJO : Orientation.map (Fin 3) J.toLinearEquiv (OF.orientation (c p)) =
      M.orientation.orientation (ι (Γ.collar 0 p)) := by
    have ho := hOF (c p)
    have hpO : M.orientation.orientation (F (c p)) =
        M.orientation.orientation (ι (Γ.collar 0 p)) :=
      DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.orientation_apply_eq_of_eq
        M (F (c p)) (ι (Γ.collar 0 p)) hpoint
    exact ho.trans hpO
  have hleft := markedOrientation_comp_inverse L H.toLinearEquiv
    (K.orientation.orientation (Γ.collar 0 p)) (M.orientation.orientation (ι (Γ.collar 0 p))) hHO
  have hright := markedOrientation_comp_inverse R J.toLinearEquiv
    (OF.orientation (c p)) (M.orientation.orientation (ι (Γ.collar 0 p))) hJO
  rw [hL] at hleft
  rw [hR] at hright
  have hn : Orientation.map (Fin 3) L.symm (K.orientation.orientation (Γ.collar 0 p)) =
      -Orientation.map (Fin 3) R.symm (S.orientation.orientation (c p)) :=
    markedNative_reversing K S hK hS (Γ.collar 0) c (Γ.source_eq 0) hc hrev DehnFilling.torusBase
  have hsamePoint : OF.orientation (c p) = S.orientation.orientation (c p) := by
    apply (Orientation.map (Fin 3) R.symm).injective
    have hh := orientation_map_trans_symm_surgerySignedNormalReflection_eq_neg B A (M.orientation.orientation (ι (Γ.collar 0 p)))
    have heO := hright.symm.trans (hh.trans (congrArg Neg.neg hleft))
    exact heO.trans (by simpa only [neg_neg] using congrArg Neg.neg hn)
  let : ConnectedSpace S.Carrier := g.surjective.connectedSpace g.continuous
  have hsame : OF = S.orientation := OF.eq_of_eq_at S.orientation (c p) hsamePoint
  refine ⟨differentialEquivOfBijective S.model (𝓡 3) F hFb y, rfl, ?_⟩
  have hy := hOF y
  rw [hsame] at hy
  exact hy

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section RestoredFactorPointOrientation

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable (M Q : ConnectedClosedOrientedManifold.{u} 3)
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (F : c.toBallChart.interior → Q.Carrier)
  (hsF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F)
  (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier)
  (hsι : ContMDiff K.model (𝓡 3) ∞ ι)
  (hO : ∀ k, ∃ L : TangentSpace K.model k ≃L[ℝ] TangentSpace (𝓡 3) (ι k),
    L.toContinuousLinearMap = mfderiv K.model (𝓡 3) ι k ∧
    Orientation.map (Fin 3) L.toLinearEquiv (K.orientation.orientation k) =
      M.orientation.orientation (ι k))
  (hmem : ∀ k, ι k ∈ c.toBallChart.interior)
  (A : K.Carrier → Q.Carrier)
  (hA : IsOrientedFold (C := K) (W := Geometrization.carrier Q) A)
  (hsquare : ∀ k, F ⟨ι k, hmem k⟩ = A k)

include hsι hO hA hsquare in
theorem restoredFactorPointOrientation (k : K.Carrier) :
    Orientation.map (Fin 3)
      ((hsF ⟨ι k, hmem k⟩).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (M.orientation.orientation (ι k)) = Q.orientation.orientation (F ⟨ι k, hmem k⟩) := by
  let liftι : K.Carrier → c.toBallChart.interior := fun x => ⟨ι x, hmem x⟩
  have hslift : ContMDiff K.model (𝓡 3) ∞ liftι :=
    (ContMDiff.subtypeVal_comp_iff c.toBallChart.interior liftι).mp hsι
  have hderiv : mfderiv K.model (𝓡 3) liftι k = mfderiv K.model (𝓡 3) ι k :=
    (DifferentialGeometry.Topology.Manifold.mfderiv_comp_open_val
      K.model (𝓡 3) c.toBallChart.interior liftι hslift k).symm
  have hcomp : F ∘ liftι = A := funext hsquare
  obtain ⟨L, hL, hoL⟩ := hO k
  obtain ⟨R, hR, hoR⟩ := hA k
  let D := ((hsF (liftι k)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hlin : L.toLinearEquiv.trans D = R := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 3) F (liftι k) (L v) = R v
    erw [DFunLike.congr_fun hL v]
    rw [← hderiv]
    erw [← mfderiv_comp_apply k (hsF.mdifferentiable (by simp) (liftι k))
      (hslift.mdifferentiable (by simp) k), hcomp]
    exact (hR v).symm
  change Orientation.map (Fin 3) D (M.orientation.orientation (ι k)) = _
  erw [← hoL, ← DifferentialGeometry.Topology.orientation_map_trans L.toLinearEquiv D, hlin]
  erw [hsquare k]
  exact hoR

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

end RestoredFactorPointOrientation
