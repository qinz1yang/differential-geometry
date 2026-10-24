import DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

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

private theorem deriv_snd_slice_eq_fderiv {G : ℝ × ℝ → E} {u t : ℝ}
    (h : DifferentiableAt ℝ G (u, t)) :
    deriv (fun v : ℝ => G (u, v)) t = fderiv ℝ G (u, t) (0, 1) := by
  have hincl : HasFDerivAt (fun v : ℝ => (u, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right u t
  have hG : HasFDerivAt G (fderiv ℝ G (u, t)) (u, t) := h.hasFDerivAt
  have hcomp : HasFDerivAt (fun v : ℝ => G (u, v))
      ((fderiv ℝ G (u, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
    hG.comp t hincl
  calc
    deriv (fun v : ℝ => G (u, v)) t = (fderiv ℝ (fun v : ℝ => G (u, v)) t) 1 := rfl
    _ = ((fderiv ℝ G (u, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 := by rw [hcomp.fderiv]
    _ = fderiv ℝ G (u, t) (0, 1) := rfl

private theorem deriv_fst_slice_eq_fderiv {G : ℝ × ℝ → E} {u t : ℝ}
    (h : DifferentiableAt ℝ G (u, t)) :
    deriv (fun v : ℝ => G (v, t)) u = fderiv ℝ G (u, t) (1, 0) := by
  have hincl : HasFDerivAt (fun v : ℝ => (v, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) u :=
    hasFDerivAt_prodMk_left u t
  have hG : HasFDerivAt G (fderiv ℝ G (u, t)) (u, t) := h.hasFDerivAt
  have hcomp : HasFDerivAt (fun v : ℝ => G (v, t))
      ((fderiv ℝ G (u, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) u :=
    hG.comp u hincl
  calc
    deriv (fun v : ℝ => G (v, t)) u = (fderiv ℝ (fun v : ℝ => G (v, t)) u) 1 := rfl
    _ = ((fderiv ℝ G (u, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 := by rw [hcomp.fderiv]
    _ = fderiv ℝ G (u, t) (1, 0) := rfl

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
    exact (deriv_snd_slice_eq_fderiv (G := G)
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
    exact (deriv_fst_slice_eq_fderiv (G := G)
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
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : ℝ → E × E → ℝ}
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
