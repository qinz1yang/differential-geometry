module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry
namespace Analysis
namespace ODE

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

end ODE
end Analysis
end DifferentialGeometry

end
