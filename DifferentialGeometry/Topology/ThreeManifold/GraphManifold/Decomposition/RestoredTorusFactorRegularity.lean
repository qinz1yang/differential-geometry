module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MarkedRestorationOrientation
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable (M : ConnectedClosedOrientedManifold.{u} 3) {N : CompactCarrier.{u}}
  (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
    (PlaneLift.{u} × Circle) M.Carrier ∞)
  (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
  (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier) (Γ : Geometrization.GraphPresentation.BoundaryTori K 1)
  (hΓ : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
    ι (Γ.collar 0 p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
  (S : CompactCarrier.{u}) (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
  (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (ε : Bool) (E : Geometrization.GraphPresentation.BoundaryTori S 1)
  (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
  (hg : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
    g (solidCollar.{u} 1 (p.1, halfSpaceScale hσ p.2)) =
      E.collar 0 (ψ p.1, halfSpaceScale hσ p.2))
  (F : M.Carrier → N.Carrier)
  (q : PartialDiffeomorph signedCollarModel N.model (Torus × ℝ) N.Carrier ∞)
  (hq : q.source = signedCollarSource)
  (α : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  (a : ℝ) (ha : 0 < a)
  (η : ℝ) (hη : 0 < η)
  (hL : ∀ (t : Torus) (s : ℝ) (hs : 0 ≤ s), s < η →
    F (ι (Γ.collar 0 (t, halfSpacePoint s hs))) = q (α t, -(s / a)))
  (hR : ∀ (t : Torus) (s : ℝ) (hs : 0 ≤ s), s < η →
    F (markedRestorationFill M φ S g ε
      (E.collar 0 (markedRestorationMatching ψ ε t, halfSpacePoint s hs))) = q (α t, s / a))

private theorem restoredCompressedCollar_eq (S : CompactCarrier.{u})
    (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (E : Geometrization.GraphPresentation.BoundaryTori S 1)
    (σ : ℝ) (hσ : 0 < σ)
    (hg : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
      g (solidCollar.{u} 1 (p.1, halfSpaceScale hσ p.2)) =
        E.collar 0 (ψ p.1, halfSpaceScale hσ p.2))
    (t : Torus) (s : ℝ) (hs : 0 ≤ s) (hsσ : s < σ) :
    g (solidCollar.{u} 1 (t, halfSpacePoint s hs)) = E.collar 0 (ψ t, halfSpacePoint s hs) := by
  let q := (halfSpaceScale hσ).symm (halfSpacePoint s hs)
  have hq : halfSpaceScale hσ q = halfSpacePoint s hs :=
    (halfSpaceScale hσ).apply_symm_apply _
  have hcoord : σ * q.val 0 = s := by
    rw [← halfSpaceScale_coord hσ, hq]
    rfl
  have hp : (t, q) ∈ halfCollarSource := by
    change q.val 0 < 1
    have hlt : σ * q.val 0 < σ * 1 := by
      rw [hcoord, mul_one]
      exact hsσ
    exact lt_of_mul_lt_mul_left hlt hσ.le
  have he := hg (t, q) hp
  simpa only [hq] using he

theorem restoredTorusCollar_positive (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier) (Γ : Geometrization.GraphPresentation.BoundaryTori K 1)
    (hΓ : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
      ι (Γ.collar 0 p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
    (t : Torus) (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) :
    ι (Γ.collar 0 (t, halfSpacePoint s hs)) =
      regularFibreRestorationSignedTube M φ (t, s) := by
  exact (hΓ (t, halfSpacePoint s hs) hs1).trans
    (regularFibreRestorationSignedTube_apply M φ (t, s)).symm

theorem restoredTorusCollar_negative (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (S : CompactCarrier.{u}) (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (ε : Bool) (E : Geometrization.GraphPresentation.BoundaryTori S 1)
    (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hg : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
      g (solidCollar.{u} 1 (p.1, halfSpaceScale hσ p.2)) =
        E.collar 0 (ψ p.1, halfSpaceScale hσ p.2))
    (t : Torus) (s : ℝ) (hs : 0 ≤ s) (hsσ : s < σ) :
    markedRestorationFill M φ S g ε
        (E.collar 0 (markedRestorationMatching ψ ε t, halfSpacePoint s hs)) =
      regularFibreRestorationSignedTube M φ (t, -s) := by
  have hp : (t, halfSpacePoint s hs) ∈ halfCollarSource := hsσ.trans_le hσ1
  have he : markedRestorationSolidMap S g ε (solidCollar.{u} 1 (t, halfSpacePoint s hs)) =
      E.collar 0 (markedRestorationMatching ψ ε t, halfSpacePoint s hs) := by
    cases ε
    · exact restoredCompressedCollar_eq S g ψ E σ hσ hg t s hs hsσ
    · have hψ : boundaryPortMarkedReflection ψ (ψ t) = ψ (t.1, t.2⁻¹) := by
        rw [boundaryPortMarkedReflection_apply, ψ.symm_apply_apply]
      exact ((congrArg g (boundedPlugSolidReflection_collar (t, halfSpacePoint s hs))).trans
        (restoredCompressedCollar_eq S g ψ E σ hσ hg (t.1, t.2⁻¹) s hs hsσ)).trans
        (congrArg (fun a : Torus => E.collar 0 (a, halfSpacePoint s hs)) hψ.symm)
  have h1 : markedRestorationFill M φ S g ε
        (E.collar 0 (markedRestorationMatching ψ ε t, halfSpacePoint s hs)) =
      regularFibreRestorationFill M φ (solidCollar.{u} 1 (t, halfSpacePoint s hs)) := by
    unfold markedRestorationFill
    rw [← he, (markedRestorationSolidMap S g ε).symm_apply_apply]
  have h2 : regularFibreRestorationFill M φ (solidCollar.{u} 1 (t, halfSpacePoint s hs)) =
      φ (ULift.up ((1 - s / 2) • (t.1 : ℂ)), t.2) :=
    regularFibreRestorationFill_collar M φ hp
  have h3 : (1 - s / 2) • (t.1 : ℂ) = (1 + -s / 2) • (t.1 : ℂ) := by
    congr 1
    ring
  have h4 : φ (ULift.up ((1 + -s / 2) • (t.1 : ℂ)), t.2) =
      regularFibreRestorationSignedTube M φ (t, -s) :=
    (regularFibreRestorationSignedTube_apply M φ (t, -s)).symm
  exact h1.trans (h2.trans ((congrArg (fun z : ℂ => φ (ULift.up z, t.2)) h3).trans h4))

theorem exists_restoredTorusCollarCoordinates (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
    (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier) (Γ : Geometrization.GraphPresentation.BoundaryTori K 1)
    (hΓ : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
      ι (Γ.collar 0 p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
    (S : CompactCarrier.{u}) (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (ε : Bool) (E : Geometrization.GraphPresentation.BoundaryTori S 1)
    (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hg : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
      g (solidCollar.{u} 1 (p.1, halfSpaceScale hσ p.2)) =
        E.collar 0 (ψ p.1, halfSpaceScale hσ p.2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (t : Torus) (s : ℝ) (hs : 0 ≤ s), s < δ →
      ι (Γ.collar 0 (t, halfSpacePoint s hs)) =
          regularFibreRestorationSignedTube M φ (t, s) ∧
      markedRestorationFill M φ S g ε
          (E.collar 0 (markedRestorationMatching ψ ε t, halfSpacePoint s hs)) =
        regularFibreRestorationSignedTube M φ (t, -s) ∧
      (regularFibreRestorationSignedTube M φ).symm
          (ι (Γ.collar 0 (t, halfSpacePoint s hs))) = (t, s) ∧
      (regularFibreRestorationSignedTube M φ).symm
          (markedRestorationFill M φ S g ε
            (E.collar 0 (markedRestorationMatching ψ ε t, halfSpacePoint s hs))) = (t, -s) := by
  refine ⟨σ, hσ, hσ1, ?_⟩
  intro t s hs hsσ
  have hs1 := hsσ.trans_le hσ1
  have hl := restoredTorusCollar_positive M φ K ι Γ hΓ t s hs hs1
  have hr := restoredTorusCollar_negative M φ S g ψ ε E σ hσ hσ1 hg t s hs hsσ
  have hp : (t, s) ∈ (regularFibreRestorationSignedTube M φ).source := by
    rw [regularFibreRestorationSignedTube_source M φ h3]
    exact ⟨lt_of_lt_of_le neg_one_lt_zero hs, hs1⟩
  have hn : (t, -s) ∈ (regularFibreRestorationSignedTube M φ).source := by
    rw [regularFibreRestorationSignedTube_source M φ h3]
    exact ⟨neg_lt_neg_iff.mpr hs1, lt_of_le_of_lt (neg_nonpos.mpr hs) zero_lt_one⟩
  refine ⟨hl, hr, ?_, ?_⟩
  · rw [hl]
    exact (regularFibreRestorationSignedTube M φ).toPartialEquiv.left_inv hp
  · rw [hr]
    exact (regularFibreRestorationSignedTube M φ).toPartialEquiv.left_inv hn

theorem restoredTorusNativeSolidCoordinates
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
    (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier) (Γ : Geometrization.GraphPresentation.BoundaryTori K 1)
    (hΓ : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
      ι (Γ.collar 0 p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2)) :
    let S := regularFibreRestorationSolid (solidAtlas.orientation planeCircleOrientation)
    let E := regularFibreRestorationBoundary (solidAtlas.orientation planeCircleOrientation)
    let g := Diffeomorph.refl (𝓡∂ 3) solidSet.{u} ∞
    let ψ := Diffeomorph.refl torusModel Torus ∞
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (t : Torus) (s : ℝ) (hs : 0 ≤ s), s < δ →
      ι (Γ.collar 0 (t, halfSpacePoint s hs)) =
          regularFibreRestorationSignedTube M φ (t, s) ∧
      markedRestorationFill M φ S g true
          (E.collar 0 (markedRestorationMatching ψ true t, halfSpacePoint s hs)) =
        regularFibreRestorationSignedTube M φ (t, -s) ∧
      (regularFibreRestorationSignedTube M φ).symm
          (ι (Γ.collar 0 (t, halfSpacePoint s hs))) = (t, s) ∧
      (regularFibreRestorationSignedTube M φ).symm
          (markedRestorationFill M φ S g true
            (E.collar 0 (markedRestorationMatching ψ true t, halfSpacePoint s hs))) = (t, -s) := by
  apply exists_restoredTorusCollarCoordinates M φ h3 K ι Γ hΓ _ _ _ true _
    (1 / 2) (by norm_num) (by norm_num)
  intro p hp
  rfl

include h3 hΓ hσ hσ1 hg hq ha hη hL hR in
theorem restoredTorusFactor_isLocalDiffeomorphAt (t : Torus) :
    IsLocalDiffeomorphAt (𝓡 3) N.model ∞ F
      (regularFibreRestorationSignedTube M φ (t, 0)) := by
  let R := regularFibreRestorationSignedTube M φ
  let A : (Torus × ℝ) ≃ₘ⟮signedCollarModel, signedCollarModel⟯ (Torus × ℝ) :=
    α.prodCongr ((realScale ha).symm.trans negDiffeomorph)
  have hA (p : Torus × ℝ) : A p = (α p.1, -(p.2 / a)) := by
    refine Prod.ext rfl ?_
    change -(a⁻¹ * p.2) = -(p.2 / a)
    rw [div_eq_mul_inv, mul_comm]
  let qA := A.toPartialDiffeomorph.trans q
  have hqA : (t, (0 : ℝ)) ∈ qA.source := by
    change (t, (0 : ℝ)) ∈ univ ∧ A (t, 0) ∈ q.source
    rw [hA, hq]
    exact ⟨mem_univ _, by
      change -1 < -(0 / a) ∧ -(0 / a) < 1
      rw [zero_div, neg_zero]
      norm_num⟩
  have hloc := qA.isLocalDiffeomorphAt signedCollarModel N.model ∞ hqA
  have heq : (F ∘ R) =ᶠ[𝓝 (t, (0 : ℝ))] qA := by
    have hμ : 0 < min σ η := lt_min hσ hη
    have hv : {p : Torus × ℝ | p.2 ∈ Ioo (-(min σ η)) (min σ η)} ∈
        𝓝 (t, (0 : ℝ)) :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨by linarith, hμ⟩
    filter_upwards [hv] with p hp
    change F (regularFibreRestorationSignedTube M φ p) = q (A p)
    rw [hA]
    by_cases hs : 0 ≤ p.2
    · have hsσ : p.2 < σ := hp.2.trans_le (min_le_left σ η)
      have hsη : p.2 < η := hp.2.trans_le (min_le_right σ η)
      have hr := restoredTorusCollar_positive M φ K ι Γ hΓ p.1 p.2 hs
        (hsσ.trans_le hσ1)
      rw [← hr]
      exact hL p.1 p.2 hs hsη
    · have hs0 : 0 ≤ -p.2 := (neg_pos.mpr (lt_of_not_ge hs)).le
      have hsσ : -p.2 < σ := by have hm := min_le_left σ η; linarith [hp.1]
      have hsη : -p.2 < η := by have hm := min_le_right σ η; linarith [hp.1]
      have hr := restoredTorusCollar_negative M φ S g ψ ε E σ hσ hσ1 hg
        p.1 (-p.2) hs0 hsσ
      rw [neg_neg] at hr
      rw [← hr, hR p.1 (-p.2) hs0 hsη, neg_div]
  have hcomp := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq heq hloc
  apply isLocalDiffeomorphAt_of_comp hcomp
  apply R.isLocalDiffeomorphAt signedCollarModel (𝓡 3) ∞
  rw [regularFibreRestorationSignedTube_source M φ h3]
  change -1 < (0 : ℝ) ∧ 0 < 1
  norm_num

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
