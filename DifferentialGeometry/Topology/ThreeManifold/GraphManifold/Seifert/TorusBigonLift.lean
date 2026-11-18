module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClass
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

open AnnulusStraightening

theorem exists_lift_of_torusMatrix_eq_one (φ : TDiff) (h : torusMatrix φ = 1) :
    ∃ Φ : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), (∀ p, φ (torusCover p) = torusCover (Φ p)) ∧
      ∀ (p : ℝ × ℝ) (m n : ℤ), Φ (p.1 + m, p.2 + n) = ((Φ p).1 + m, (Φ p).2 + n) := by
  obtain ⟨Φ, -, hlift, -, hdeck⟩ := exists_torusLiftDiffeomorph φ
    (p₀ := 0) (q₀ := torusSection (φ (torusCover 0))) (torusCover_torusSection _).symm
  refine ⟨Φ, hlift, fun p m n => ?_⟩
  obtain ⟨h1, h2⟩ := hdeck p m n
  simp only [h, Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_mul, zero_mul, add_zero,
    zero_add] at h1 h2
  exact Prod.ext h1 h2

theorem alphaCircle_cexp (t : ℝ) : alphaCircle (cexp t) = torusCover (t, 0) := by
  rw [torusCover_eq]
  exact Prod.ext rfl cexp_zero.symm

theorem betaCircle_cexp (w : ℝ) : betaCircle (cexp w) = torusCover (0, w) := by
  rw [torusCover_eq]
  exact Prod.ext cexp_zero.symm rfl

theorem deriv_lift_ne_zero {f : Circle → Circle} (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hfg : ∀ t, f (cexp t) = cexp (g t)) {t : ℝ}
    (hd : mfderiv (𝓡 1) (𝓡 1) f (cexp t) ≠ 0) : deriv g t ≠ 0 := by
  intro h0
  apply hd
  have hcomp : f ∘ cexp = cexp ∘ g := funext hfg
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (f ∘ cexp) t
      ((mfderiv (𝓡 1) (𝓡 1) f (cexp t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cexp t)) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (contMDiff_cexp.mdifferentiableAt (by simp)).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (cexp ∘ g) t
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cexp (g t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t)) :=
    (contMDiff_cexp.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (hg.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL' := hL.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hcomp.symm)
  have huniq := hasMFDerivAt_unique hL' hR
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t = 0 := by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0]
    simp
  obtain ⟨e, he⟩ := (isLocalDiffeomorph_cexp t).isInvertible_mfderiv (by simp)
  ext v
  have hv := DFunLike.congr_fun huniq (e.symm v)
  rw [h3] at hv
  simp only [ContinuousLinearMap.comp_apply, zero_apply, map_zero] at hv
  have hev : (e : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 1) (cexp t)) (e.symm v) = v :=
    e.apply_symm_apply v
  rw [← he, hev] at hv
  exact hv

end DifferentialGeometry.Topology.ThreeManifold.Seifert
