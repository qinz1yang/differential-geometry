module

public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry
namespace Analysis
namespace Calculus.Variation

lemma deriv_prodMk_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × ℝ → E} {s t : ℝ} (hH : DifferentiableAt ℝ H (s, t)) :
    deriv (fun x : ℝ => H (x, t)) s = (fderiv ℝ H (s, t)) (1, 0) := by
  have hline : HasDerivAt (fun x : ℝ => (x, (t : ℝ))) (1, 0) s :=
    HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const (x := s) t)
  exact (hH.hasFDerivAt.comp_hasDerivAt s hline).deriv

lemma deriv_prodMk_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × ℝ → E} {s t : ℝ} (hH : DifferentiableAt ℝ H (s, t)) :
    deriv (fun y : ℝ => H (s, y)) t = (fderiv ℝ H (s, t)) (0, 1) := by
  have hline : HasDerivAt (fun y : ℝ => (s, y)) (0, 1) t :=
    HasDerivAt.prodMk (hasDerivAt_const (x := t) s) (hasDerivAt_id t)
  exact (hH.hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma deriv_deriv_fst_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × ℝ → E} {t : ℝ}
    (hHfd : DifferentiableAt ℝ (fderiv ℝ H) (0, t))
    (hH : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ H (0, y)) :
    deriv (fun t' : ℝ => deriv (fun s : ℝ => H (s, t')) 0) t =
      (fderiv ℝ (fderiv ℝ H) (0, t) (0, 1)) (1, 0) := by
  have hline : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) ((0 : ℝ), (1 : ℝ)) t :=
    HasDerivAt.prodMk (hasDerivAt_const (x := t) (0 : ℝ)) (hasDerivAt_id t)
  have hfd := hHfd.hasFDerivAt.comp_hasDerivAt t hline
  have hderiv := hfd.clm_apply
    (hasDerivAt_const (x := t) ((1 : ℝ), (0 : ℝ)))
  have hderiv' : HasDerivAt (fun y : ℝ => (fderiv ℝ H (0, y)) (1, 0))
      ((fderiv ℝ (fderiv ℝ H) (0, t) (0, 1)) (1, 0)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.map_zero, add_zero] using hderiv
  have heq : (fun t' : ℝ => deriv (fun s : ℝ => H (s, t')) 0) =ᶠ[𝓝 t]
      (fun y : ℝ => (fderiv ℝ H (0, y)) (1, 0)) := by
    filter_upwards [hH] with y hy
    exact deriv_prodMk_fst hy
  exact (hderiv'.congr_of_eventuallyEq heq).deriv

private lemma deriv_deriv_snd_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × ℝ → E} {t : ℝ}
    (hHfd : DifferentiableAt ℝ (fderiv ℝ H) (0, t))
    (hH : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ H (x, t)) :
    deriv (fun s : ℝ => deriv (fun y : ℝ => H (s, y)) t) 0 =
      (fderiv ℝ (fderiv ℝ H) (0, t) (1, 0)) (0, 1) := by
  have hline : HasDerivAt (fun x : ℝ => (x, (t : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
    HasDerivAt.prodMk (hasDerivAt_id 0) (hasDerivAt_const (x := 0) t)
  have hfd := hHfd.hasFDerivAt.comp_hasDerivAt 0 hline
  have hderiv := hfd.clm_apply (hasDerivAt_const (x := 0) ((0 : ℝ), (1 : ℝ)))
  have hderiv' : HasDerivAt (fun x : ℝ => (fderiv ℝ H (x, t)) (0, 1))
      ((fderiv ℝ (fderiv ℝ H) (0, t) (1, 0)) (0, 1)) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.map_zero, add_zero] using hderiv
  have heq : (fun s : ℝ => deriv (fun y : ℝ => H (s, y)) t) =ᶠ[𝓝 0]
      (fun x : ℝ => (fderiv ℝ H (x, t)) (0, 1)) := by
    filter_upwards [hH] with x hx
    exact deriv_prodMk_snd hx
  exact (hderiv'.congr_of_eventuallyEq heq).deriv

theorem variationField_isJacobi_of_secondOrderODE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E → E}
    (hF : ContDiff ℝ 2 (fun q : ℝ × E × E => F q.1 q.2.1 q.2.2))
    {f : ℝ → ℝ → E}
    (hf : ContDiff ℝ 3 (fun q : ℝ × ℝ => f q.1 q.2))
    (hsol : ∀ s t, deriv (deriv (fun u => f s u)) t =
      F t (f s t) (deriv (fun u => f s u) t)) :
    ∀ t, deriv (deriv (fun t' => deriv (fun s => f s t') 0)) t =
      fderiv ℝ (fun q : E × E => F t q.1 q.2)
        (f 0 t, deriv (fun u => f 0 u) t)
        (deriv (fun s => f s t) 0, deriv (fun s => deriv (fun u => f s u) t) 0) := by
  intro t
  let U : ℝ × ℝ → E := fun q => f q.1 q.2
  let G : ℝ × ℝ → E := fun q => deriv (fun u => f q.1 u) q.2
  have hU : ContDiff ℝ 3 U := by
    simpa only [U] using hf
  have hU_at : DifferentiableAt ℝ U (0, t) :=
    hU.contDiffAt.differentiableAt (by norm_num)
  have hG_eq : ∀ q : ℝ × ℝ, G q = (fderiv ℝ U q) (0, 1) := by
    rintro ⟨s, u⟩
    have hline : HasDerivAt (fun v : ℝ => (s, v)) (0, 1) u := by
      exact HasDerivAt.prodMk (hasDerivAt_const (x := u) s) (hasDerivAt_id u)
    have hcomp := (hU.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u hline
    simpa only [G, U, Function.comp_def] using hcomp.deriv
  have hG' : ContDiff ℝ 2 (fun q : ℝ × ℝ => (fderiv ℝ U q) (0, 1)) := by
    have hfd : ContDiff ℝ 2
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (fderiv ℝ U p.1) p.2) :=
      hU.contDiff_fderiv_apply (m := 2) (n := 3) (by norm_num)
    exact hfd.comp (contDiff_id.prodMk contDiff_const)
  have hG : ContDiff ℝ 2 G := by
    convert hG' using 1
    funext q
    exact hG_eq q
  have hG_at : DifferentiableAt ℝ G (0, t) :=
    hG.contDiffAt.differentiableAt (by norm_num)
  have hUfd : ContDiff ℝ 2 (fderiv ℝ U) :=
    hU.fderiv_right (m := 2) (by norm_num)
  have hGfd : ContDiff ℝ 1 (fderiv ℝ G) :=
    hG.fderiv_right (m := 1) (by norm_num)
  have hU_smooth : ∀ p : ℝ × ℝ, DifferentiableAt ℝ U p :=
    fun p => hU.contDiffAt.differentiableAt (by norm_num)
  have hG_smooth : ∀ p : ℝ × ℝ, DifferentiableAt ℝ G p :=
    fun p => hG.contDiffAt.differentiableAt (by norm_num)
  let Phi : E × E → E := fun q => F t q.1 q.2
  have hPhi : ContDiff ℝ 2 Phi := by
    have hembed : ContDiff ℝ 2 (fun q : E × E => ((t, q.1, q.2) : ℝ × E × E)) :=
      contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
    simpa only [Phi, Function.comp_def] using hF.comp hembed
  have hPhi_at : DifferentiableAt ℝ Phi (f 0 t, G (0, t)) :=
    hPhi.contDiffAt.differentiableAt (by norm_num)
  have hf_line : HasDerivAt (fun s : ℝ => f s t) (deriv (fun s : ℝ => f s t) 0) 0 := by
    have hline : HasDerivAt (fun s : ℝ => (s, t)) (1, 0) 0 := by
      exact HasDerivAt.prodMk (hasDerivAt_id (x := (0 : ℝ))) (hasDerivAt_const (x := 0) t)
    have hcomp := (hU.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hline
    exact hcomp.congr_deriv hcomp.deriv.symm
  have hG_line : HasDerivAt (fun s : ℝ => G (s, t)) (deriv (fun s : ℝ => G (s, t)) 0) 0 := by
    have hline : HasDerivAt (fun s : ℝ => (s, t)) (1, 0) 0 := by
      exact HasDerivAt.prodMk (hasDerivAt_id (x := (0 : ℝ))) (hasDerivAt_const (x := 0) t)
    have hcomp := hG_at.hasFDerivAt.comp_hasDerivAt 0 hline
    exact hcomp.congr_deriv hcomp.deriv.symm
  have hchain_has : HasDerivAt
      (fun s : ℝ => deriv (deriv (fun u : ℝ => f s u)) t)
      ((fderiv ℝ Phi (f 0 t, G (0, t)))
        (deriv (fun s : ℝ => f s t) 0, deriv (fun s : ℝ => G (s, t)) 0)) 0 := by
    have hcomp := hPhi_at.hasFDerivAt.comp_hasDerivAt 0 (hf_line.prodMk hG_line)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with s
    simp only [Phi, Function.comp_apply]
    rw [hsol s t]
  have hchain : deriv (fun s : ℝ => deriv (deriv (fun u : ℝ => f s u)) t) 0 =
      fderiv ℝ (fun q : E × E => F t q.1 q.2)
        (f 0 t, deriv (fun u : ℝ => f 0 u) t)
        (deriv (fun s : ℝ => f s t) 0,
          deriv (fun s : ℝ => deriv (fun u : ℝ => f s u) t) 0) := by
    simpa only [Phi, G] using hchain_has.deriv
  let V : ℝ → E := fun t' => deriv (fun s : ℝ => f s t') 0
  have hV_eq : deriv V = fun t' => deriv (fun s : ℝ => G (s, t')) 0 := by
    funext x
    have hUsymm : IsSymmSndFDerivAt ℝ U (0, x) :=
      (hU.contDiffAt).isSymmSndFDerivAt (by norm_num)
    rw [show deriv V x =
        (fderiv ℝ (fderiv ℝ U) (0, x) (0, 1)) (1, 0) by
          simpa only [V] using deriv_deriv_fst_snd (H := U) (t := x)
            (hUfd.contDiffAt.differentiableAt (by norm_num))
            (Filter.Eventually.of_forall fun y => hU_smooth (0, y))]
    rw [show deriv (fun s : ℝ => G (s, x)) 0 =
        (fderiv ℝ (fderiv ℝ U) (0, x) (1, 0)) (0, 1) by
          simpa only [G, U] using deriv_deriv_snd_fst (H := U) (t := x)
            (hUfd.contDiffAt.differentiableAt (by norm_num))
            (Filter.Eventually.of_forall fun s => hU_smooth (s, x))]
    exact hUsymm.eq (0, 1) (1, 0)
  have hG_symm : deriv (fun t' => deriv (fun s : ℝ => G (s, t')) 0) t =
      deriv (fun s : ℝ => deriv (fun u : ℝ => G (s, u)) t) 0 := by
    have hGsymm : IsSymmSndFDerivAt ℝ G (0, t) :=
      (hG.contDiffAt).isSymmSndFDerivAt (by norm_num)
    rw [deriv_deriv_fst_snd (H := G) (t := t)
        (hGfd.contDiffAt.differentiableAt (by norm_num))
        (Filter.Eventually.of_forall fun y => hG_smooth (0, y)),
      deriv_deriv_snd_fst (H := G) (t := t)
        (hGfd.contDiffAt.differentiableAt (by norm_num))
        (Filter.Eventually.of_forall fun s => hG_smooth (s, t))]
    exact hGsymm.eq (0, 1) (1, 0)
  have hV2 : deriv (deriv V) t =
      deriv (fun s : ℝ => deriv (deriv (fun u : ℝ => f s u)) t) 0 := by
    rw [hV_eq, hG_symm]
  change deriv (deriv V) t = _
  rw [hV2]
  exact hchain

end Calculus.Variation
end Analysis
end DifferentialGeometry

end

end

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Calculus

universe uE

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_prod_apply_eq_add {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E × F → G} {p : E × F}
    (hφ : DifferentiableAt ℝ φ p) (a : E) (b : F) :
    fderiv ℝ φ p (a, b) =
      fderiv ℝ (fun x : E => φ (x, p.2)) p.1 a +
        fderiv ℝ (fun y : F => φ (p.1, y)) p.2 b := by
  have hinl : HasFDerivAt (fun x : E => (x, p.2)) (ContinuousLinearMap.inl ℝ E F) p.1 :=
    hasFDerivAt_prodMk_left p.1 p.2
  have hinr : HasFDerivAt (fun y : F => (p.1, y)) (ContinuousLinearMap.inr ℝ E F) p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have h1 : HasFDerivAt (fun x : E => φ (x, p.2))
      ((fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ E F)) p.1 :=
    hφ.hasFDerivAt.comp p.1 hinl
  have h2 : HasFDerivAt (fun y : F => φ (p.1, y))
      ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ E F)) p.2 :=
    hφ.hasFDerivAt.comp p.2 hinr
  calc
    fderiv ℝ φ p (a, b) = fderiv ℝ φ p ((a, 0) + (0, b)) := by
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    _ = fderiv ℝ φ p (a, 0) + fderiv ℝ φ p (0, b) := by rw [map_add]
    _ = ((fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ E F)) a +
          ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ E F)) b := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply]
    _ = fderiv ℝ (fun x : E => φ (x, p.2)) p.1 a +
          fderiv ℝ (fun y : F => φ (p.1, y)) p.2 b := by
      rw [h1.fderiv, h2.fderiv]

private theorem deriv_snd_slice_contDiff_one {f : ℝ → ℝ → E}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv (f p.1) p.2) := by
  let G : ℝ × ℝ → E := fun p => f p.1 p.2
  have hG : ContDiff ℝ 2 G := hf
  have hfd : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ G p.1 p.2) :=
    hf.contDiff_fderiv_apply (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hpath : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p, ((0, 1) : ℝ × ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hfd' : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ G p (0, 1)) :=
    hfd.comp hpath
  have hfun : (fun p : ℝ × ℝ => fderiv ℝ G p (0, 1)) =
      (fun p : ℝ × ℝ => deriv (f p.1) p.2) := by
    funext p
    exact (Variation.deriv_prodMk_snd (H := G)
      ((hG.differentiable (by norm_num)) p)).symm
  rwa [hfun] at hfd'

private theorem deriv_fst_slice_contDiff_one {f : ℝ → ℝ → E}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv (fun u : ℝ => f u p.2) p.1) := by
  let G : ℝ × ℝ → E := fun p => f p.1 p.2
  have hG : ContDiff ℝ 2 G := hf
  have hfd : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ G p.1 p.2) :=
    hf.contDiff_fderiv_apply (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hpath : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p, ((1, 0) : ℝ × ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hfd' : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ G p (1, 0)) :=
    hfd.comp hpath
  have hfun : (fun p : ℝ × ℝ => fderiv ℝ G p (1, 0)) =
      (fun p : ℝ × ℝ => deriv (fun u : ℝ => f u p.2) p.1) := by
    funext p
    exact (Variation.deriv_prodMk_fst (H := G)
      ((hG.differentiable (by norm_num)) p)).symm
  rwa [hfun] at hfd'

private theorem hasDerivAt_lagrangian_slice
    {L : ℝ → E × E → ℝ}
    (hL : ContDiff ℝ 2 (fun q : ℝ × E × E => L q.1 (q.2.1, q.2.2)))
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2)) (t : ℝ) :
    HasDerivAt (fun u : ℝ => L t (f u t, deriv (f u) t))
      ((fderiv ℝ (fun x : E => L t (x, deriv (f 0) t)) (f 0 t))
          (deriv (fun u : ℝ => f u t) 0) +
        (fderiv ℝ (fun v : E => L t (f 0 t, v)) (deriv (f 0) t))
          (deriv (fun u : ℝ => deriv (f u) t) 0)) 0 := by
  let Gt : ℝ → E := fun u => f u t
  let Dt : ℝ → E := fun u => deriv (f u) t
  let φ : E × E → ℝ := fun p => L t p
  have hG : HasDerivAt Gt (deriv Gt 0) 0 :=
    (((hf.comp ((contDiff_id.prodMk contDiff_const) :
      ContDiff ℝ 2 (fun u : ℝ => (u, t)))).differentiable (by norm_num)) 0).hasDerivAt
  have hD : HasDerivAt Dt (deriv Dt 0) 0 := by
    have hdt : ContDiff ℝ 1 Dt := by
      have h := (deriv_snd_slice_contDiff_one (f := f) hf).comp
        ((contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ 1 (fun u : ℝ => (u, t)))
      convert h using 1
      funext u
      rfl
    exact ((hdt.differentiable (by norm_num)) 0).hasDerivAt
  have hφ : HasFDerivAt φ (fderiv ℝ φ (Gt 0, Dt 0)) (Gt 0, Dt 0) := by
    have hLt : ContDiff ℝ 2 (fun p : E × E => L t p) := by
      have hpath : ContDiff ℝ 2 (fun p : E × E => (t, p)) :=
        contDiff_const.prodMk contDiff_id
      have h := hL.comp hpath
      convert h using 1
      funext p
      rfl
    exact (hLt.differentiable (by norm_num) (Gt 0, Dt 0)).hasFDerivAt
  have hpair : HasDerivAt (fun u : ℝ => (Gt u, Dt u)) (deriv Gt 0, deriv Dt 0) 0 :=
    hG.prodMk hD
  have hcomp0 := hφ.comp_hasDerivAt (f := fun u : ℝ => (Gt u, Dt u)) (x := 0) hpair
  have hcomp : HasDerivAt (fun u : ℝ => φ (Gt u, Dt u))
      (fderiv ℝ φ (Gt 0, Dt 0) (deriv Gt 0, deriv Dt 0)) 0 := by
    convert hcomp0 using 1
    funext u
    rfl
  have hcalc : fderiv ℝ φ (Gt 0, Dt 0) (deriv Gt 0, deriv Dt 0) =
      (fderiv ℝ (fun x : E => L t (x, deriv (f 0) t)) (f 0 t))
          (deriv (fun u : ℝ => f u t) 0) +
        (fderiv ℝ (fun v : E => L t (f 0 t, v)) (deriv (f 0) t))
          (deriv (fun u : ℝ => deriv (f u) t) 0) := by
    rw [fderiv_prod_apply_eq_add hφ.differentiableAt (deriv Gt 0) (deriv Dt 0)]
  refine hcomp.congr_deriv ?_
  exact hcalc

private theorem continuous_fderiv_slice {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (fun t : ℝ => fderiv ℝ (fun y : ℝ => g (y, t)) 0) := by
  have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ g p) :=
    hg.continuous_fderiv (by norm_num)
  have hpath : Continuous (fun t : ℝ => ((0 : ℝ), t)) :=
    continuous_const.prodMk continuous_id
  have hcomp : Continuous
      (fun t : ℝ => (fderiv ℝ g ((0 : ℝ), t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
    (hfd.comp hpath).clm_comp continuous_const
  refine hcomp.congr ?_
  intro t
  have hdiff : DifferentiableAt ℝ g ((0 : ℝ), t) :=
    (hg.differentiable (by norm_num)) ((0 : ℝ), t)
  exact (hdiff.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_left (0 : ℝ) t)).fderiv.symm

theorem hasDerivAt_integral_lagrangian {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ → E × E → ℝ}
    (hL : ContDiff ℝ 2 (fun q : ℝ × E × E => L q.1 (q.2.1, q.2.2)))
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2)) (a b : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in a..b, L s (f u s, deriv (f u) s))
      (∫ s in a..b,
        (fderiv ℝ (fun x : E => L s (x, deriv (f 0) s)) (f 0 s))
            (deriv (fun u : ℝ => f u s) 0) +
          (fderiv ℝ (fun v : E => L s (f 0 s, v)) (deriv (f 0) s))
            (deriv (fun u : ℝ => deriv (f u) s) 0)) 0 := by
  let G : ℝ × ℝ → E := fun p => f p.1 p.2
  let D : ℝ × ℝ → E := fun p => deriv (f p.1) p.2
  let lag : ℝ → ℝ → ℝ := fun u s => L s (f u s, deriv (f u) s)
  have hG : ContDiff ℝ 1 G := hf.of_le (by norm_num)
  have hD : ContDiff ℝ 1 D := deriv_snd_slice_contDiff_one hf
  have hL1 : ContDiff ℝ 1 (fun q : ℝ × E × E => L q.1 (q.2.1, q.2.2)) :=
    hL.of_le (by norm_num)
  have hpair : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.2, (G p, D p))) :=
    contDiff_snd.prodMk (hG.prodMk hD)
  have hlag_global : ContDiff ℝ 1 (fun p : ℝ × ℝ => L p.2 (G p, D p)) :=
    hL1.comp hpair
  have hlag : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => lag p.1 p.2) (univ ×ˢ univ) := by
    have hfun : (fun p : ℝ × ℝ => lag p.1 p.2) =
        (fun p : ℝ × ℝ => L p.2 (G p, D p)) := by
      funext p
      rfl
    rw [hfun]
    exact hlag_global.contDiffOn
  have hparam := hasFDerivAt_paramInt lag univ isOpen_univ a b univ isOpen_univ
    (by intro t ht; exact mem_univ t) 0 (mem_univ 0) hlag
  have hslicecont : Continuous (fun t : ℝ => fderiv ℝ (fun y : ℝ => lag y t) 0) :=
    continuous_fderiv_slice hlag_global
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ (fun y : ℝ => lag y t) 0)
      volume a b := hslicecont.intervalIntegrable a b
  have hderiv := hparam.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hint 1] at hderiv
  refine hderiv.congr_deriv ?_
  apply intervalIntegral.integral_congr
  intro t ht
  exact (hasDerivAt_lagrangian_slice hL hf t).deriv

end DifferentialGeometry.Analysis.Calculus
