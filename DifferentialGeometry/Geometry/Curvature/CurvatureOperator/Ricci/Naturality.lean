module

public import Mathlib.LinearAlgebra.Trace
public import DifferentialGeometry.Geometry.Connection.LeviCivita.CovariantDerivative.Pointwise
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

open DifferentialGeometry.Geometry.Metric.Pullback

public section


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open scoped Manifold ContDiff

open _root_.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma pushforward_eval
    (Φ : M ≃ₘ⟮I, I⟯ M) (Y : ∀ x : M, TangentSpace I x) (b : M) :
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y b = mfderiv I I (⇑Φ) (Φ.symm b) (Y (Φ.symm b)) := by
  conv_lhs => rw [show b = Φ (Φ.symm b) from (Φ.apply_symm_apply b).symm]
  exact DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ Y (Φ.symm b)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma pushforward_covApply_eq
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {Y Z : ∀ x : M, TangentSpace I x}
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ
        (covApply (leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric g Φ)) Y Z)
      = covApply (leviCivitaConnection (I := I) g) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y)
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z) := by
  funext b
  obtain ⟨y, rfl⟩ := Φ.surjective b
  change DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ
      (covApply (leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric g Φ)) Y Z) (Φ y) =
    (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z) (Φ y)
      (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y (Φ y))
  rw [DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ _ y,
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ Y y]
  have hZ_at : MDifferentiableAt I I.tangent (T% Z) y :=
    (hZ y).mdifferentiableAt (by simp)
  simpa only [covApply] using
    leviCivitaConnection_covariantDerivative_pullback_pointwise (I := I) g Φ (Y y) hZ_at

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannSec_pullback_pointwise
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {X Y Z : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    mfderiv I I (⇑Φ) x
        (riemannSec (leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric g Φ)) X Y Z x)
      = riemannSec (leviCivitaConnection (I := I) g)
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y)
            (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z) (Φ x) := by
  set cov₁ := leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric g Φ) with hcov₁_def
  set cov₂ := leviCivitaConnection (I := I) g with hcov₂_def
  set X' := DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X with hX'_def
  set Y' := DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y with hY'_def
  set Z' := DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z with hZ'_def
  rw [riemannSec_def, riemannSec_def]
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
  have hcovYZ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply cov₁ Y Z)) := by
    have hZ_le : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% Z) := by simpa using hZ
    intro x'
    exact (covApply_contMDiffOn (cov := cov₁) hY hZ_le).contMDiffAt (Filter.univ_mem)
  have hcovYZ_at : MDifferentiableAt I I.tangent (T% (covApply cov₁ Y Z)) x :=
    (hcovYZ_smooth x).mdifferentiableAt (by simp)
  have hterm1 : mfderiv I I (⇑Φ) x (cov₁.toFun (covApply cov₁ Y Z) x (X x))
      = cov₂.toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ (covApply cov₁ Y Z)) (Φ x)
          (mfderiv I I (⇑Φ) x (X x)) :=
    leviCivitaConnection_covariantDerivative_pullback_pointwise (I := I) g Φ (X x)
      hcovYZ_at
  have hcovXZ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply cov₁ X Z)) := by
    have hZ_le : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% Z) := by simpa using hZ
    intro x'
    exact (covApply_contMDiffOn (cov := cov₁) hX hZ_le).contMDiffAt (Filter.univ_mem)
  have hcovXZ_at : MDifferentiableAt I I.tangent (T% (covApply cov₁ X Z)) x :=
    (hcovXZ_smooth x).mdifferentiableAt (by simp)
  have hterm2 : mfderiv I I (⇑Φ) x (cov₁.toFun (covApply cov₁ X Z) x (Y x))
      = cov₂.toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ (covApply cov₁ X Z)) (Φ x)
          (mfderiv I I (⇑Φ) x (Y x)) :=
    leviCivitaConnection_covariantDerivative_pullback_pointwise (I := I) g Φ (Y x)
      hcovXZ_at
  have hZ_at : MDifferentiableAt I I.tangent (T% Z) x :=
    (hZ x).mdifferentiableAt (by simp)
  have hterm3 : mfderiv I I (⇑Φ) x (cov₁.toFun Z x (mlieBracket I X Y x))
      = cov₂.toFun Z' (Φ x) (mfderiv I I (⇑Φ) x (mlieBracket I X Y x)) := by
    have h := leviCivitaConnection_covariantDerivative_pullback_pointwise (I := I) g Φ
      (mlieBracket I X Y x) hZ_at
    exact h
  rw [hterm1, hterm2, hterm3]
  have hcovYZ_eq := pushforward_covApply_eq (I := I) g Φ (Y := Y) hZ
  have hcovXZ_eq := pushforward_covApply_eq (I := I) g Φ (Y := X) hZ
  have hX_eval : mfderiv I I (⇑Φ) x (X x) = X' (Φ x) := by
    rw [hX'_def]; exact (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ X x).symm
  have hY_eval : mfderiv I I (⇑Φ) x (Y x) = Y' (Φ x) := by
    rw [hY'_def]; exact (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ Y x).symm
  have hX_at : MDifferentiableAt I I.tangent (T% X) (Φ.symm (Φ x)) := by
    rw [Φ.symm_apply_apply]
    exact (hX x).mdifferentiableAt (by simp)
  have hY_at : MDifferentiableAt I I.tangent (T% Y) (Φ.symm (Φ x)) := by
    rw [Φ.symm_apply_apply]
    exact (hY x).mdifferentiableAt (by simp)
  have hbracket_pf : DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ (mlieBracket I X Y) (Φ x)
      = mfderiv I I (⇑Φ) x (mlieBracket I X Y x) :=
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ (mlieBracket I X Y) x
  have hbracket_nat :
      mlieBracket I X' Y' (Φ x) = DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ (mlieBracket I X Y) (Φ x) := by
    rw [hX'_def, hY'_def]
    exact DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_mlieBracket (I := I) Φ X Y (Φ x) hX_at hY_at
  have hbracket_eq : mfderiv I I (⇑Φ) x (mlieBracket I X Y x) = mlieBracket I X' Y' (Φ x) := by
    rw [← hbracket_pf, hbracket_nat]
  rw [hcovYZ_eq, hcovXZ_eq, hX_eval, hY_eval, hbracket_eq]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannOp_pullback_pointwise
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w u : TangentSpace I x) :
    mfderiv I I (⇑Φ) x
        (riemannOp (leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric g Φ)) x u v w)
      = riemannOp (leviCivitaConnection (I := I) g) (Φ x)
          (mfderiv I I (⇑Φ) x u)
          (mfderiv I I (⇑Φ) x v)
          (mfderiv I I (⇑Φ) x w) := by
  classical
  set U := smoothExtensionTangent (I := I) x u
  set V := smoothExtensionTangent (I := I) x v
  set W := smoothExtensionTangent (I := I) x w
  have hU : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% U) := smoothExtensionTangent_contMDiff x u
  have hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V) := smoothExtensionTangent_contMDiff x v
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W) := smoothExtensionTangent_contMDiff x w
  have hU_eq : U x = u := smoothExtensionTangent_eq x u
  have hV_eq : V x = v := smoothExtensionTangent_eq x v
  have hW_eq : W x = w := smoothExtensionTangent_eq x w
  rw [show u = U x from hU_eq.symm, show v = V x from hV_eq.symm, show w = W x from hW_eq.symm]
  rw [riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric g Φ))
        hU hV hW]
  rw [riemannSec_pullback_pointwise (I := I) g Φ hU hV hW]
  have hPushU : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ U)) :=
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_contMDiff (I := I) Φ hU
  have hPushV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ V)) :=
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_contMDiff (I := I) Φ hV
  have hPushW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ W)) :=
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_contMDiff (I := I) Φ hW
  rw [← riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g) hPushU hPushV hPushW]
  rw [DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ U x,
      DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ V x,
      DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ W x]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma ricciEndo_conjugation
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) :
    ricciEndo (I := I) (Diffeomorph.pullbackMetric g Φ) x v w
      = ((mfderiv I I (⇑Φ.symm) (Φ x)).toLinearMap.comp
            ((ricciEndo (I := I) g (Φ x)
                (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w)).comp
              (mfderiv I I (⇑Φ) x).toLinearMap)) := by
  apply LinearMap.ext
  intro Z
  change riemannOp (leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric g Φ)) x Z v w
    = mfderiv I I (⇑Φ.symm) (Φ x)
        (riemannOp (leviCivitaConnection (I := I) g) (Φ x)
          (mfderiv I I (⇑Φ) x Z)
          (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w))
  rw [← riemannOp_pullback_pointwise (I := I) g Φ x v w Z]
  rw [DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.mfderiv_symm_self (I := I) Φ x]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_pullback
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) (Diffeomorph.pullbackMetric g Φ) x v w
      = ricciTensor (I := I) g (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  classical
  rw [ricciTensor_apply (I := I) (Diffeomorph.pullbackMetric g Φ) x v w,
      ricciTensor_apply (I := I) g (Φ x) (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w)]
  rw [ricciEndo_conjugation (I := I) g Φ x v w]
  set e : TangentSpace I x ≃L[ℝ] TangentSpace I (Φ x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv (I := I) Φ (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x with he_def
  have he_coe : (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) = mfderiv I I (⇑Φ) x :=
    Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) (x := x) (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hsymm_coe : (e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x)
      = mfderiv I I (⇑Φ.symm) (Φ x) := by
    apply ContinuousLinearMap.ext
    intro y
    have h2 : mfderiv I I (⇑Φ) x (mfderiv I I (⇑Φ.symm) (Φ x) y) = y :=
      DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.mfderiv_self_symm (I := I) Φ x y
    have hee : (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) (e.symm y) = y := e.right_inv y
    have h1' : mfderiv I I (⇑Φ) x (e.symm y) = y := by
      rw [← he_coe]; exact hee
    have hinj : Function.Injective (mfderiv I I (⇑Φ) x) := by
      intro a₁ a₂ h
      have h' : (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) a₁
          = (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) a₂ := by rw [he_coe]; exact h
      exact e.injective h'
    exact hinj (h1'.trans h2.symm)
  set F := ricciEndo (I := I) g (Φ x) (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w) with hF_def
  have hreplace_outer : ((mfderiv I I (⇑Φ.symm) (Φ x)).toLinearMap.comp
        (F.comp (mfderiv I I (⇑Φ) x).toLinearMap)) =
      ((e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x).toLinearMap.comp
        (F.comp (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)).toLinearMap)) := by
    have h1 : ((e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x).toLinearMap :
        TangentSpace I (Φ x) →ₗ[ℝ] TangentSpace I x) =
        (mfderiv I I (⇑Φ.symm) (Φ x)).toLinearMap := by rw [hsymm_coe]
    have h2 : ((e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)).toLinearMap :
        TangentSpace I x →ₗ[ℝ] TangentSpace I (Φ x)) =
        (mfderiv I I (⇑Φ) x).toLinearMap := by rw [he_coe]
    exact congrArg₂
      (fun (Lout : TangentSpace I (Φ x) →ₗ[ℝ] TangentSpace I x)
          (Lin : TangentSpace I x →ₗ[ℝ] TangentSpace I (Φ x)) =>
        Lout.comp (F.comp Lin)) h1.symm h2.symm
  rw [hreplace_outer]
  have hconj : (e.toLinearEquiv.symm.conj F :
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
      ((e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x).toLinearMap.comp
        (F.comp (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)).toLinearMap)) := by
    rw [LinearEquiv.conj_apply]
    rfl
  rw [← hconj]
  exact LinearMap.trace_conj' F e.toLinearEquiv.symm

end DifferentialGeometry.Geometry.Curvature
