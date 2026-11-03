module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Jacobi

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_apply_symm_of_eventually_symm {Γ : E → E →L[ℝ] E →L[ℝ] E} {y : E}
    (hΓ : DifferentiableAt ℝ Γ y) (hsymm : ∀ᶠ z in 𝓝 y, ∀ u v : E, Γ z u v = Γ z v u)
    (a u v : E) : fderiv ℝ Γ y a u v = fderiv ℝ Γ y a v u := by
  have hu : HasFDerivAt (fun z => Γ z u v) ((ContinuousLinearMap.apply ℝ E v).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) u).comp (fderiv ℝ Γ y))) y :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) u).hasFDerivAt.comp y hΓ.hasFDerivAt)
  have hv : HasFDerivAt (fun z => Γ z v u) ((ContinuousLinearMap.apply ℝ E u).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v).comp (fderiv ℝ Γ y))) y :=
    (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v).hasFDerivAt.comp y hΓ.hasFDerivAt)
  have heq : (fun z => Γ z u v) =ᶠ[𝓝 y] (fun z => Γ z v u) := by
    filter_upwards [hsymm] with z hz
    exact hz u v
  have h := (hu.congr_of_eventuallyEq heq.symm).unique hv
  exact congrArg (fun L : E →L[ℝ] E => L a) h

theorem connectionFormCurvature_cyclic {Γ : E → E →L[ℝ] E →L[ℝ] E} {y : E}
    (hsy : ∀ u v : E, Γ y u v = Γ y v u) (hdsy : ∀ a u v : E, fderiv ℝ Γ y a u v = fderiv ℝ Γ y a v u)
    (X Y Z : E) :
    connectionFormCurvature Γ y X Y Z + connectionFormCurvature Γ y Y Z X +
      connectionFormCurvature Γ y Z X Y = 0 := by
  unfold connectionFormCurvature
  rw [hdsy Y Z X, hdsy Z X Y, hdsy X Z Y, hsy Z X, hsy Y X, hsy Z Y]
  abel

theorem jacobi_covariant_eq {Γ : E → E →L[ℝ] E →L[ℝ] E} {y : E}
    (hsy : ∀ u v : E, Γ y u v = Γ y v u) (hdsy : ∀ a u v : E, fderiv ℝ Γ y a u v = fderiv ℝ Γ y a v u)
    (J U K : E) :
    (-(fderiv ℝ Γ y J U U) - (2 : ℝ) • Γ y K U) +
        ((fderiv ℝ Γ y U U + Γ y (-(Γ y U U))) J + Γ y U K) =
      -(connectionFormCurvature Γ y J U U) - Γ y U (K + Γ y U J) := by
  unfold connectionFormCurvature
  rw [add_apply, map_neg, neg_apply, map_add, two_smul, hdsy U U J, hsy K U, hsy (Γ y U U) J,
    hsy J U]
  abel

theorem hasDerivAt_jacobi_covariant {Γ : E → E →L[ℝ] E →L[ℝ] E} {x U J K : ℝ → E} {h : ℝ}
    (hΓ : DifferentiableAt ℝ Γ (x h)) (hsym : ∀ᶠ y in 𝓝 (x h), ∀ u v : E, Γ y u v = Γ y v u)
    (hx : HasDerivAt x (U h) h) (hU : HasDerivAt U (-(Γ (x h) (U h) (U h))) h)
    (hJ : HasDerivAt J (K h) h)
    (hK : HasDerivAt K (-(fderiv ℝ Γ (x h) (J h) (U h) (U h)) - (2 : ℝ) • Γ (x h) (K h) (U h)) h) :
    HasDerivAt (fun τ => K τ + Γ (x τ) (U τ) (J τ))
      (-(connectionFormCurvature Γ (x h) (J h) (U h) (U h)) -
        Γ (x h) (U h) (K h + Γ (x h) (U h) (J h))) h := by
  have hΓx : HasDerivAt (fun τ => Γ (x τ)) (fderiv ℝ Γ (x h) (U h)) h :=
    hΓ.hasFDerivAt.comp_hasDerivAt h hx
  have h1 := (hΓx.clm_apply hU).clm_apply hJ
  have h2 := hK.add h1
  convert h2 using 1
  exact (jacobi_covariant_eq hsym.self_of_nhds
    (fderiv_apply_symm_of_eventually_symm hΓ hsym) (J h) (U h) (K h)).symm

theorem hasDerivAt_pairing_of_parallel {b : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x Z W : ℝ → E} {h : ℝ} {u z₁ : E}
    (hb : DifferentiableAt ℝ b (x h))
    (hcompat : ∀ w p q : E, fderiv ℝ b (x h) w p q = b (x h) (Γ (x h) w p) q + b (x h) p (Γ (x h) w q))
    (hx : HasDerivAt x u h) (hZ : HasDerivAt Z z₁ h) (hW : HasDerivAt W (-(Γ (x h) u (W h))) h) :
    HasDerivAt (fun τ => b (x τ) (Z τ) (W τ)) (b (x h) (z₁ + Γ (x h) u (Z h)) (W h)) h := by
  have hbx : HasDerivAt (fun τ => b (x τ)) (fderiv ℝ b (x h) u) h :=
    hb.hasFDerivAt.comp_hasDerivAt h hx
  have h1 := (hbx.clm_apply hZ).clm_apply hW
  convert h1 using 1
  rw [add_apply, map_neg, hcompat, map_add, add_apply]
  abel

theorem hasDerivAt_equation_of_geodesic_family {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {Y V : ℝ × ℝ → E} {t₀ h₀ : ℝ} (hY : ContDiffAt ℝ 2 Y (t₀, h₀)) (hV : ContDiffAt ℝ 2 V (t₀, h₀))
    (hΓ : DifferentiableAt ℝ Γ (Y (t₀, h₀)))
    (hsym : ∀ᶠ y in 𝓝 (Y (t₀, h₀)), ∀ u v : E, Γ y u v = Γ y v u)
    (hgY : ∀ᶠ z in 𝓝 (t₀, h₀), HasDerivAt (fun s => Y (z.1, s)) (V z) z.2)
    (hgV : ∀ᶠ z in 𝓝 (t₀, h₀), HasDerivAt (fun s => V (z.1, s)) (-(Γ (Y z) (V z) (V z))) z.2) :
    HasDerivAt (fun s => fderiv ℝ Y (t₀, s) ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ V (t₀, h₀) ((1 : ℝ), (0 : ℝ))) h₀ ∧
      HasDerivAt (fun s => fderiv ℝ V (t₀, s) ((1 : ℝ), (0 : ℝ)))
        (-(fderiv ℝ Γ (Y (t₀, h₀)) (fderiv ℝ Y (t₀, h₀) ((1 : ℝ), (0 : ℝ))) (V (t₀, h₀))
            (V (t₀, h₀))) -
          (2 : ℝ) • Γ (Y (t₀, h₀)) (fderiv ℝ V (t₀, h₀) ((1 : ℝ), (0 : ℝ))) (V (t₀, h₀))) h₀ := by
  set z₀ : ℝ × ℝ := (t₀, h₀) with hz₀
  set e₁ : ℝ × ℝ := ((1 : ℝ), (0 : ℝ)) with he₁
  set e₂ : ℝ × ℝ := ((0 : ℝ), (1 : ℝ)) with he₂
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hYev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ Y z :=
    (hY.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have hVev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ V z :=
    (hV.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have hDY : DifferentiableAt ℝ (fderiv ℝ Y) z₀ :=
    (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hDV : DifferentiableAt ℝ (fderiv ℝ V) z₀ :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsymY : ∀ a c, fderiv ℝ (fderiv ℝ Y) z₀ a c = fderiv ℝ (fderiv ℝ Y) z₀ c a :=
    hY.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hsymV : ∀ a c, fderiv ℝ (fderiv ℝ V) z₀ a c = fderiv ℝ (fderiv ℝ V) z₀ c a :=
    hV.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hsl : ∀ z : ℝ × ℝ, HasDerivAt (fun s : ℝ => (z.1, s)) e₂ z.2 := fun z =>
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hline : HasDerivAt (fun t : ℝ => (t, h₀)) e₁ t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ h₀)
  have hAY : (fun z => fderiv ℝ Y z e₂) =ᶠ[𝓝 z₀] V := by
    filter_upwards [hYev, hgY] with z hz hg
    have h := hz.hasFDerivAt.comp_hasDerivAt z.2 (hsl z)
    exact h.unique hg
  have hAV : (fun z => fderiv ℝ V z e₂) =ᶠ[𝓝 z₀] fun z => -(Γ (Y z) (V z) (V z)) := by
    filter_upwards [hVev, hgV] with z hz hg
    have h := hz.hasFDerivAt.comp_hasDerivAt z.2 (hsl z)
    exact h.unique hg
  have happ : ∀ (G : ℝ × ℝ → E), DifferentiableAt ℝ (fderiv ℝ G) z₀ → ∀ a : ℝ × ℝ,
      fderiv ℝ (fun z => fderiv ℝ G z e₂) z₀ a = fderiv ℝ (fderiv ℝ G) z₀ a e₂ := by
    intro G hG a
    have h : HasFDerivAt (fun z => fderiv ℝ G z e₂)
        ((ContinuousLinearMap.apply ℝ E e₂).comp (fderiv ℝ (fderiv ℝ G) z₀)) z₀ :=
      (ContinuousLinearMap.apply ℝ E e₂).hasFDerivAt.comp z₀ hG.hasFDerivAt
    rw [h.fderiv]
    rfl
  have hslice : ∀ (G : ℝ × ℝ → E), DifferentiableAt ℝ (fderiv ℝ G) z₀ →
      HasDerivAt (fun s => fderiv ℝ G (t₀, s) e₁) (fderiv ℝ (fderiv ℝ G) z₀ e₂ e₁) h₀ := by
    intro G hG
    exact ((ContinuousLinearMap.apply ℝ E e₁).hasFDerivAt.comp z₀ hG.hasFDerivAt).comp_hasDerivAt
      h₀ (hsl z₀)
  refine ⟨?_, ?_⟩
  · refine (hslice Y hDY).congr_deriv ?_
    rw [hsymY e₂ e₁, ← happ Y hDY e₁, hAY.fderiv_eq]
  · refine (hslice V hDV).congr_deriv ?_
    rw [hsymV e₂ e₁, ← happ V hDV e₁, hAV.fderiv_eq]
    have hYd : DifferentiableAt ℝ Y z₀ := hYev.self_of_nhds
    have hVd : DifferentiableAt ℝ V z₀ := hVev.self_of_nhds
    have hf : DifferentiableAt ℝ (fun z => -(Γ (Y z) (V z) (V z))) z₀ :=
      (((hΓ.comp z₀ hYd).clm_apply hVd).clm_apply hVd).neg
    have hl1 := hf.hasFDerivAt.comp_hasDerivAt t₀ hline
    have hYl : HasDerivAt (fun t => Y (t, h₀)) (fderiv ℝ Y z₀ e₁) t₀ :=
      hYd.hasFDerivAt.comp_hasDerivAt t₀ hline
    have hVl : HasDerivAt (fun t => V (t, h₀)) (fderiv ℝ V z₀ e₁) t₀ :=
      hVd.hasFDerivAt.comp_hasDerivAt t₀ hline
    have hΓl : HasDerivAt (fun t => Γ (Y (t, h₀))) (fderiv ℝ Γ (Y z₀) (fderiv ℝ Y z₀ e₁)) t₀ :=
      hΓ.hasFDerivAt.comp_hasDerivAt t₀ hYl
    have hl2 := ((hΓl.clm_apply hVl).clm_apply hVl).neg
    have heq := hl1.unique hl2
    change fderiv ℝ (fun z => -(Γ (Y z) (V z) (V z))) z₀ e₁ = _ at heq
    rw [heq, add_apply, hsym.self_of_nhds (V z₀) (fderiv ℝ V z₀ e₁), two_smul]
    abel

end Jacobi
