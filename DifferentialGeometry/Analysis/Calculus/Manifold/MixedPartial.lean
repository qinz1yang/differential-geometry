module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Analysis

private theorem model_spatial_fderiv_eq_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : ℝ → E → G)
    {s : ℝ} {x V : E}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × E => F p.1 p.2) (s, x)) :
    (fderiv ℝ (F s) x) V =
      (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (s, x)) (0, V) := by
  let A : ℝ × E → G := fun p => F p.1 p.2
  let L : E → ℝ × E := fun y => (s, y)
  have hA : DifferentiableAt ℝ A (s, x) :=
    hF.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hL : DifferentiableAt ℝ L x := by
    fun_prop
  have hcomp := fderiv_comp (𝕜 := ℝ) (x := x) (f := L) (g := A) hA hL
  have hLderiv : (fderiv ℝ L x) V = (0, V) := by
    rw [DifferentiableAt.fderiv_prodMk]
    · simp
    · fun_prop
    · fun_prop
  change (fderiv ℝ (A ∘ L) x) V = (fderiv ℝ A (s, x)) (0, V)
  rw [hcomp]
  change (fderiv ℝ A (s, x)) ((fderiv ℝ L x) V) =
    (fderiv ℝ A (s, x)) (0, V)
  rw [hLderiv]

private theorem model_hasDerivAt_fixed_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : ℝ × E → G) (t : ℝ) (x : E)
    (hA : DifferentiableAt ℝ A (t, x)) :
    HasDerivAt (fun s : ℝ => A (s, x))
      ((fderiv ℝ A (t, x)) (1, 0)) t := by
  let L : ℝ → ℝ × E := fun s => (s, x)
  have hL : DifferentiableAt ℝ L t := by
    fun_prop
  have hcomp := (hA.hasFDerivAt.comp t hL.hasFDerivAt).hasDerivAt
  have hLderiv : (fderiv ℝ L t) 1 = (1, 0) := by
    rw [DifferentiableAt.fderiv_prodMk]
    · simp
    · fun_prop
    · fun_prop
  change HasDerivAt (A ∘ L)
    ((fderiv ℝ A (t, x)) ((fderiv ℝ L t) 1)) t at hcomp
  rw [hLderiv] at hcomp
  exact hcomp

theorem eventually_fderiv_fst_eq_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : ℝ → E → G} {t : ℝ} {y₀ : E}
    (hΦ : ContDiffAt ℝ 2 (fun p : ℝ × E => Φ p.1 p.2) (t, y₀)) :
    (fun y : E => (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)) (1, 0))
      =ᶠ[nhds y₀] fun y : E => deriv (fun s : ℝ => Φ s y) t := by
  have hcont : ∀ᶠ y in nhds y₀,
      ContDiffAt ℝ 2 (fun p : ℝ × E => Φ p.1 p.2) (t, y) := by
    have hpair : Tendsto (fun y : E => (t, y)) (nhds y₀) (nhds (t, y₀)) := by
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk tendsto_id
    exact hpair.eventually (hΦ.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞))
  filter_upwards [hcont] with y hy
  let A : ℝ × E → G := fun p => Φ p.1 p.2
  let L : ℝ → ℝ × E := fun s => (s, y)
  have hline : HasDerivAt L (1, 0) t := by
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const (x := t) (c := y))
  have hAdiff : DifferentiableAt ℝ A (t, y) :=
    hy.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hchart : HasDerivAt (fun s => A (L s)) ((fderiv ℝ A (t, y)) (1, 0)) t := by
    have h := hAdiff.hasFDerivAt.comp_hasDerivAt t hline
    simpa [A, L, Function.comp_def] using h
  have hslice : ContDiffAt ℝ 2 (fun s : ℝ => A (s, y)) t := by
    have hlin : ContDiffAt ℝ 2 (fun s : ℝ => (s, y)) t :=
      contDiffAt_id.prodMk contDiffAt_const
    simpa [A, Function.comp_def] using hy.comp t hlin
  have htime : HasDerivAt (fun s : ℝ => A (s, y))
      (deriv (fun s : ℝ => A (s, y)) t) t :=
    (hslice.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  exact (htime.unique hchart).symm

theorem hasDerivAt_fderiv_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : ℝ → E → G)
    {t : ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × E => F p.1 p.2) (t, x)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (F s) x)
      (fderiv ℝ
        (fun y : E => (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (t, y)) (1, 0))
        x) t := by
  let Gfun : ℝ × E → G := fun p => F p.1 p.2
  let A : ℝ × E → (ℝ × E →L[ℝ] G) := fun p => fderiv ℝ Gfun p
  let B : ℝ × E → G := fun p => (fderiv ℝ Gfun p) (1, 0)
  let inr : E →L[ℝ] ℝ × E :=
    (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  let post : (ℝ × E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) G).flip inr
  have hAcont : ContDiffAt ℝ 1 A (t, x) := by
    simpa [A, Gfun] using
      (hF.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num))
  have hA : DifferentiableAt ℝ A (t, x) :=
    hAcont.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have h0 := model_hasDerivAt_fixed_snd A t x hA
  have hpost := (post.hasFDerivAt (x := A (t, x))).comp_hasDerivAt t h0
  have h_event :
      ∀ᶠ s in 𝓝 t,
        ContDiffAt ℝ 2 (fun p : ℝ × E => F p.1 p.2) (s, x) := by
    have hmap : ContinuousAt (fun s : ℝ => (s, x)) t := by
      fun_prop
    exact hmap.eventually
      (hF.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞))
  have hleft : (fun s : ℝ => fderiv ℝ (F s) x) =ᶠ[𝓝 t]
      fun s : ℝ => post (A (s, x)) := by
    filter_upwards [h_event] with s hs
    ext V
    have h := model_spatial_fderiv_eq_of_contDiffAt F (V := V) hs
    change (fderiv ℝ (F s) x) V = (fderiv ℝ Gfun (s, x)) (0, V)
    exact h
  have hderiv : post (fderiv ℝ A (t, x) (1, 0)) =
      fderiv ℝ
        (fun y : E => (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (t, y)) (1, 0))
        x := by
    ext V
    have hB : DifferentiableAt ℝ B (t, x) := by
      have hDB : ContDiffAt ℝ 1 (fderiv ℝ Gfun) (t, x) :=
        hF.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
      exact (hDB.clm_apply contDiffAt_const).differentiableAt
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hlie := VectorField.fderiv_apply_lieBracket
      (𝕜 := ℝ) (E := ℝ × E) (F := G)
      (f := Gfun)
      (V := fun _ : ℝ × E => (1, 0))
      (W := fun _ : ℝ × E => (0, V))
      (x := (t, x))
      hF
      (by norm_num : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))
      (by fun_prop)
      (by fun_prop)
    have hlie' : (fderiv ℝ B (t, x)) (0, V) =
        (fderiv ℝ (fun p : ℝ × E => (fderiv ℝ Gfun p) (0, V)) (t, x))
          (1, 0) := by
      unfold B
      simp [VectorField.lieBracket] at hlie
      exact (sub_eq_zero.mp hlie.symm).symm
    let L : E → ℝ × E := fun y => (t, y)
    have hL : DifferentiableAt ℝ L x := by
      fun_prop
    have hcomp := fderiv_comp (𝕜 := ℝ) (x := x) (f := L) (g := B) hB hL
    have hLderiv : fderiv ℝ L x = inr := by
      have hLin : HasFDerivAt L inr x := by
        have hconst : HasFDerivAt (fun _ : E => t) (0 : E →L[ℝ] ℝ) x :=
          hasFDerivAt_const t x
        have hid : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x :=
          hasFDerivAt_id x
        simpa [L, inr] using hconst.prodMk hid
      exact hLin.fderiv
    have hslice : fderiv ℝ (fun y : E => B (t, y)) x =
        (fderiv ℝ B (t, x)).comp inr := by
      rw [show (fun y : E => B (t, y)) = B ∘ L from rfl, hcomp, hLderiv]
    have hpost_apply : post ((fderiv ℝ A (t, x)) (1, 0)) =
        ((fderiv ℝ A (t, x)) (1, 0)).comp inr := by
      simp [post, ContinuousLinearMap.compL_apply]
    change (post ((fderiv ℝ A (t, x)) (1, 0))) V =
      (fderiv ℝ (fun y : E => B (t, y)) x) V
    rw [hpost_apply, ContinuousLinearMap.comp_apply]
    rw [hslice, ContinuousLinearMap.comp_apply]
    have hinr : inr V = (0, V) := rfl
    rw [hinr]
    have hAapply : fderiv ℝ (fun p : ℝ × E => A p (0, V)) (t, x) =
        (fderiv ℝ A (t, x)).flip (0, V) := by
      rw [fderiv_clm_apply hA (differentiableAt_const (c := (0, V)) (x := (t, x)))]
      simp
    have hleftA : ((fderiv ℝ A (t, x)) (1, 0)) (0, V) =
        (fderiv ℝ (fun p : ℝ × E => A p (0, V)) (t, x)) (1, 0) := by
      rw [hAapply, ContinuousLinearMap.flip_apply]
    rw [hleftA]
    exact hlie'.symm
  have hmodel := hpost.congr_of_eventuallyEq hleft
  exact hmodel.congr_deriv hderiv

theorem writtenInExtChartAt_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : M → G) (x : M) (y : E) :
    writtenInExtChartAt I 𝓘(ℝ, G) x f y =
      f ((extChartAt I x).symm y) := by
  rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
  rfl

theorem mfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : M → G} {φ : E → G} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, G) f x)
    (hφ : writtenInExtChartAt I 𝓘(ℝ, G) x f
      =ᶠ[nhds (extChartAt I x x)] φ) :
    mfderiv I 𝓘(ℝ, G) f x = fderiv ℝ φ (extChartAt I x x) := by
  let z₀ : E := extChartAt I x x
  have hrange : Set.range I ∈ nhds z₀ := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ (I := I)]
    exact Filter.univ_mem
  rw [hf.mfderiv_abuse, fderivWithin_of_mem_nhds hrange, hφ.fderiv_eq]

private theorem contMDiffAt_of_eventuallyEq_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} {f : M → G} {x : M} {φ : E → G}
    (hφ : ContDiffAt ℝ n φ (extChartAt I x x))
    (h : writtenInExtChartAt I 𝓘(ℝ, G) x f
      =ᶠ[nhds (extChartAt I x x)] φ) :
    ContMDiffAt I 𝓘(ℝ, G) n f x := by
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  rw [ModelWithCorners.Boundaryless.range_eq_univ]
  have hcomp : (f ∘ (extChartAt I x).symm)
      =ᶠ[nhds (extChartAt I x x)] φ := by
    filter_upwards [h] with y hy
    rw [Function.comp_apply, ← writtenInExtChartAt_apply f x y]
    exact hy
  have hz : (f ∘ (extChartAt I x).symm) (extChartAt I x x) = φ (extChartAt I x x) := by
    have hy := h.self_of_nhds
    rw [Function.comp_apply, ← writtenInExtChartAt_apply f x]
    exact hy
  have hc := (hφ.contDiffWithinAt (s := Set.univ)).congr_of_eventuallyEq
    (by simpa only [nhdsWithin_univ] using hcomp) hz
  simpa [contDiffWithinAt_univ] using hc

theorem hasDerivAt_mfderiv_of_contMDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → M → G} {t : ℝ} {x : M}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, G) 2
      (fun p : ℝ × M => F p.1 p.2) (t, x)) :
    HasDerivAt (fun s : ℝ => mfderiv I 𝓘(ℝ, G) (F s) x)
      (mfderiv I 𝓘(ℝ, G) (fun y : M => deriv (fun s : ℝ => F s y) t) x) t := by
  let e := extChartAt I x
  let z₀ : E := e x
  let Φ : ℝ → E → G := fun s y => F s (e.symm y)
  have hΦ : ContDiffAt ℝ 2 (fun p : ℝ × E => Φ p.1 p.2) (t, z₀) := by
    have hsrc :=
      (contMDiffAt_iff_source
        (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, G))
        (f := fun p : ℝ × M => F p.1 p.2) (x := (t, x))).mp hF
    rw [contMDiffWithinAt_iff_contDiffWithinAt] at hsrc
    have hsrc' :
        ContDiffWithinAt ℝ 2
          (fun p : ℝ × E => F p.1 ((extChartAt I x).symm p.2))
          Set.univ (t, extChartAt I x x) := by
      convert hsrc using 1
      · ext p
        simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe_symm,
          extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
          extChartAt_coe_symm, Function.id_def]
      · rw [ModelWithCorners.Boundaryless.range_eq_univ]
      · rw [extChartAt_prod]
        rw [extChartAt_model_space_eq_id]
        rfl
    simpa [Φ, e, z₀, contDiffWithinAt_univ] using hsrc'
  have hΦ_ev : ∀ᶠ s in 𝓝 t,
      ContDiffAt ℝ 2 (fun p : ℝ × E => Φ p.1 p.2) (s, z₀) := by
    have hpair : Tendsto (fun s : ℝ => (s, z₀)) (𝓝 t) (𝓝 (t, z₀)) := by
      rw [nhds_prod_eq]
      exact tendsto_id.prodMk tendsto_const_nhds
    exact hpair.eventually (hΦ.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞))
  have hleft :
      (fun s : ℝ => mfderiv I 𝓘(ℝ, G) (F s) x) =ᶠ[𝓝 t]
        fun s : ℝ => fderiv ℝ (Φ s) z₀ := by
    filter_upwards [hΦ_ev] with s hs
    have hΦs : ContDiffAt ℝ 2 (Φ s) z₀ := by
      have hslice : ContDiffAt ℝ 2 (fun y : E => (s, y)) z₀ :=
        contDiffAt_const.prodMk contDiffAt_id
      have hcomp := hs.comp z₀ hslice
      simpa [Function.comp_def] using hcomp
    have hchart : writtenInExtChartAt I 𝓘(ℝ, G) x (F s)
        =ᶠ[nhds (extChartAt I x x)] Φ s := by
      filter_upwards [extChartAt_target_mem_nhds (I := I) x] with y hy
      exact writtenInExtChartAt_apply (F s) x y
    have hdiff : MDifferentiableAt I 𝓘(ℝ, G) (F s) x :=
      (contMDiffAt_of_eventuallyEq_chart hΦs hchart).mdifferentiableAt (by norm_num)
    exact mfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq hdiff hchart
  have hright :
      mfderiv I 𝓘(ℝ, G) (fun y : M => deriv (fun s : ℝ => F s y) t) x =
        fderiv ℝ (fun y : E => deriv (fun s : ℝ => Φ s y) t) z₀ := by
    let φ : E → G := fun y => (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)) (1, 0)
    have hφ : ContDiffAt ℝ 1 φ z₀ := by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2)) (t, z₀) :=
        hΦ.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
      have hjoint : ContDiffAt ℝ 1
          (fun p : ℝ × E => (fderiv ℝ (fun q : ℝ × E => Φ q.1 q.2) p) (1, 0))
          (t, z₀) :=
        hfd.clm_apply contDiffAt_const
      have hslice : ContDiffAt ℝ 1 (fun y : E => (t, y)) z₀ :=
        contDiffAt_const.prodMk contDiffAt_id
      simpa [φ, Function.comp_def] using hjoint.comp z₀ hslice
    have htime : (fun y : E => (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)) (1, 0))
        =ᶠ[nhds z₀] fun y : E => deriv (fun s : ℝ => Φ s y) t :=
      eventually_fderiv_fst_eq_deriv hΦ
    have hchart : writtenInExtChartAt I 𝓘(ℝ, G) x
        (fun y : M => deriv (fun s : ℝ => F s y) t)
        =ᶠ[nhds (extChartAt I x x)] φ := by
      filter_upwards [extChartAt_target_mem_nhds (I := I) x, htime] with y hy hty
      rw [writtenInExtChartAt_apply]
      exact hty.symm
    have hdiff : MDifferentiableAt I 𝓘(ℝ, G)
        (fun y : M => deriv (fun s : ℝ => F s y) t) x :=
      (contMDiffAt_of_eventuallyEq_chart hφ hchart).mdifferentiableAt (by norm_num)
    refine (mfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq hdiff hchart).trans ?_
    exact htime.fderiv_eq
  have htime : (fun y : E => (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)) (1, 0))
      =ᶠ[nhds z₀] fun y : E => deriv (fun s : ℝ => Φ s y) t :=
    eventually_fderiv_fst_eq_deriv hΦ
  have hD : fderiv ℝ
        (fun y : E => (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)) (1, 0)) z₀ =
      fderiv ℝ (fun y : E => deriv (fun s : ℝ => Φ s y) t) z₀ := by
    rw [htime.fderiv_eq]
  have hmodel := hasDerivAt_fderiv_of_contDiffAt Φ hΦ
  exact (hmodel.congr_of_eventuallyEq hleft).congr_deriv (hD.trans hright.symm)



end DifferentialGeometry.Analysis
