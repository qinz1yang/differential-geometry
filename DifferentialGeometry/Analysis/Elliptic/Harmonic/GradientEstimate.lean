module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.FundamentalSolution
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.InteriorGradient

@[expose] public section

section

noncomputable section

open InnerProductSpace
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem gradient_re_eq_conj_deriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    gradient (fun y => (f y).re) z = conj (deriv f z) := by
  have hd := Complex.reCLM.hasFDerivAt.comp z hf.hasDerivAt.complexToReal_fderiv
  have hmap : Complex.reCLM.comp (deriv f z • (1 : ℂ →L[ℝ] ℂ)) =
      toDual ℝ ℂ (conj (deriv f z)) := by
    ext v
    simp [toDual_apply_apply, Complex.inner, mul_comm]
  rw [hmap] at hd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

theorem norm_gradient_re_eq_norm_deriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    ‖gradient (fun y => (f y).re) z‖ = ‖deriv f z‖ := by
  rw [gradient_re_eq_conj_deriv hf, Complex.norm_conj]

theorem gradient_log_norm_eq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    gradient (fun y => Real.log ‖f y‖) z =
      ((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z) := by
  have hd := (hasFDerivAt_log_norm_complex hz).comp z hf.hasDerivAt.complexToReal_fderiv
  have hmap : ((‖f z‖ ^ 2)⁻¹ • innerSL ℝ (f z)).comp
        (deriv f z • (1 : ℂ →L[ℝ] ℂ)) =
      toDual ℝ ℂ (((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z)) := by
    ext v
    change ((‖f z‖ ^ 2)⁻¹ : ℝ) * inner ℝ (f z) (deriv f z * v) =
      inner ℝ (((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z)) v
    rw [real_inner_smul_left]
    congr 1
    simp [Complex.inner, mul_comm, mul_assoc]
  rw [hmap] at hd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

theorem norm_deriv_eq_norm_mul_norm_gradient_log_norm {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    ‖deriv f z‖ = ‖f z‖ * ‖gradient (fun y => Real.log ‖f y‖) z‖ := by
  rw [gradient_log_norm_eq hf hz, norm_smul, norm_mul, Complex.norm_conj,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hnorm : ‖f z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hnorm]

end DifferentialGeometry.Analysis

end

end

set_option autoImplicit false
noncomputable section

open Set Metric InnerProductSpace Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem norm_gradient_le_of_harmonicOnNhd_ball_complex
    {u : ℂ → ℝ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R))
    (hbound : ∀ z ∈ ball c R, |u z| ≤ M) :
    ‖gradient u c‖ ≤ 8 * M / R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hM : 0 ≤ M := (abs_nonneg (u c)).trans (hbound c hc)
  rcases eq_or_lt_of_le hM with hMzero | hMpos
  · have hueq : u =ᶠ[𝓝 c] (fun _ => 0) := by
      filter_upwards [ball_mem_nhds c hR] with z hz
      have hh : |u z| ≤ 0 := by simpa [← hMzero] using hbound z hz
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    rw [hueq.gradient_eq]
    simp [← hMzero]
  obtain ⟨F, hF, hFu⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let G : ℂ → ℂ := fun z => F (c + z) - F c
  have htranslate (z : ℂ) (hz : z ∈ ball 0 R) : c + z ∈ ball c R := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have hG : DifferentiableOn ℂ G (ball 0 R) := by
    intro z hz
    exact (((hF (c + z) (htranslate z hz)).differentiableAt.comp z
      ((differentiableAt_const c).add differentiableAt_id)).sub_const (F c)).differentiableWithinAt
  have hGre : MapsTo G (ball 0 R) {z : ℂ | z.re ≤ 2 * M} := by
    intro z hz
    change (F (c + z)).re - (F c).re ≤ 2 * M
    have hez : (F (c + z)).re = u (c + z) := hFu (htranslate z hz)
    have hec : (F c).re = u c := hFu hc
    rw [hez, hec]
    have h1 := (abs_le.mp (hbound (c + z) (htranslate z hz))).2
    have h2 := (abs_le.mp (hbound c hc)).1
    linarith
  have hG0 : G 0 = 0 := by simp [G]
  have hGcirc (z : ℂ) (hz : z ∈ sphere 0 (R / 2)) : ‖G z‖ ≤ 4 * M := by
    have hzn : ‖z‖ = R / 2 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hzB : z ∈ ball 0 R := by rw [mem_ball_zero_iff, hzn]; linarith
    have hh := Complex.borelCaratheodory_zero (by positivity : 0 < 2 * M)
      hG hGre hR hzB hG0
    rw [hzn] at hh
    have hconst : 2 * (2 * M) * (R / 2) / (R - R / 2) = 4 * M := by
      field_simp [hR.ne']
      ring
    rwa [hconst] at hh
  have hGderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (half_pos hR) (hG.diffContOnCl_ball (closedBall_subset_ball (by linarith))) hGcirc
  have hdG : deriv G 0 = deriv F c := by
    dsimp only [G]
    rw [deriv_sub_const, deriv_comp_const_add, add_zero]
  rw [hdG] at hGderiv
  have hgrad : gradient u c = gradient (fun z => (F z).re) c :=
    (hFu.eventuallyEq_of_mem (ball_mem_nhds c hR)).gradient_eq.symm
  rw [hgrad, norm_gradient_re_eq_norm_deriv (hF c hc).differentiableAt]
  calc
    _ ≤ 4 * M / (R / 2) := hGderiv
    _ = 8 * M / R := by ring

private theorem laplacianWithin_eq_laplacian_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s)
    {x : E} (hx : x ∈ s) :
    InnerProductSpace.laplacianWithin f s x = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hs.uniqueDiffOn hx,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
    ((hf x hx).contDiffAt (hs.mem_nhds hx)) hx]

private theorem laplacian_comp_linearIsometryEquiv_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {u : F → ℝ} {s : Set F} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) {x : E} (hx : e x ∈ s) :
    Laplacian.laplacian (u ∘ e) x = Laplacian.laplacian u (e x) := by
  have hpre : IsOpen (e ⁻¹' s) := hs.preimage e.continuous
  have hv : ContDiffOn ℝ 2 (u ∘ e) (e ⁻¹' s) :=
    hu.comp_continuousLinearMap (e : E →L[ℝ] F)
  rw [← laplacianWithin_eq_laplacian_of_isOpen hpre hv hx,
    ← laplacianWithin_eq_laplacian_of_isOpen hs hu hx]
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _ hpre.uniqueDiffOn hx
      ((stdOrthonormalBasis ℝ F).map e.symm),
    InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hs.uniqueDiffOn hx]
  apply Finset.sum_congr rfl
  intro i _
  have hcomp := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u hs.uniqueDiffOn
    (x := x) hx 2
  erw [hcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem harmonicAt_comp_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {u : F → ℝ} {x : E}
    (hu : HarmonicAt u (e x)) : HarmonicAt (u ∘ e) x := by
  constructor
  · exact hu.1.comp x e.contDiff.contDiffAt
  · have hev : ∀ᶠ y in 𝓝 (e x),
        ContDiffAt ℝ 2 u y ∧ Laplacian.laplacian u y = 0 :=
      (hu.1.eventually (by norm_num)).and hu.2
    obtain ⟨s, hsub, hsopen, hxs⟩ := _root_.mem_nhds_iff.mp hev
    have hu_s : ContDiffOn ℝ 2 u s := fun y hy => (hsub hy).1.contDiffWithinAt
    have hΔ_s : ∀ y ∈ s, Laplacian.laplacian u y = 0 := fun y hy => (hsub hy).2
    have hpre_nhds : e ⁻¹' s ∈ 𝓝 x :=
      e.continuous.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds hsopen hxs)
    filter_upwards [hpre_nhds] with y hy
    rw [laplacian_comp_linearIsometryEquiv_of_contDiffOn e hsopen hu_s hy]
    exact hΔ_s (e y) hy

private theorem norm_fderiv_comp_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial E] [Nontrivial F]
    (e : E ≃ₗᵢ[ℝ] F) {u : F → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (e x)) :
    ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖ := by
  have hcomp : fderiv ℝ (u ∘ e) x =
      (fderiv ℝ u (e x)).comp (e : E →L[ℝ] F) := by
    rw [fderiv_comp (g := u) (f := (e : E → F)) (x := x) hu
      e.toContinuousLinearEquiv.differentiableAt]
    simp [LinearIsometryEquiv.fderiv]
  rw [hcomp]
  apply le_antisymm
  · calc
      ‖(fderiv ℝ u (e x)).comp (e : E →L[ℝ] F)‖ ≤
          ‖fderiv ℝ u (e x)‖ * ‖(e : E →L[ℝ] F)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ u (e x)‖ := by
        have he1 : ‖(e : E →L[ℝ] F)‖ = 1 := e.toLinearIsometry.norm_toContinuousLinearMap
        rw [he1, mul_one]
  · have hM : ((fderiv ℝ u (e x)).comp (e : E →L[ℝ] F)).comp
        (e.symm : F →L[ℝ] E) = fderiv ℝ u (e x) := by
      ext v
      simp
    calc
      ‖fderiv ℝ u (e x)‖ = ‖((fderiv ℝ u (e x)).comp (e : E →L[ℝ] F)).comp
          (e.symm : F →L[ℝ] E)‖ := by rw [hM]
      _ ≤ ‖(fderiv ℝ u (e x)).comp (e : E →L[ℝ] F)‖ *
          ‖(e.symm : F →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(fderiv ℝ u (e x)).comp (e : E →L[ℝ] F)‖ := by
        have hsymm : ‖(e.symm : F →L[ℝ] E)‖ = 1 :=
          e.symm.toLinearIsometry.norm_toContinuousLinearMap
        rw [hsymm, mul_one]

private theorem norm_gradient_eq_norm_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {x : E} :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem norm_gradient_le_of_harmonicOnNhd_ball_of_finrank_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {u : E → ℝ} {c : E} {R M : ℝ} (hR : 0 < R)
    (h2 : Module.finrank ℝ E = 2)
    (hu : HarmonicOnNhd u (Metric.ball c R))
    (hbound : ∀ z ∈ Metric.ball c R, |u z| ≤ M) :
    ‖gradient u c‖ ≤ 8 * M / R := by
  let b : OrthonormalBasis (Fin 2) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr h2)
  let e : E ≃ₗᵢ[ℝ] ℂ := b.repr.trans Complex.orthonormalBasisOneI.repr.symm
  let v : ℂ → ℝ := u ∘ e.symm
  have hmem : ∀ z : ℂ, e.symm z ∈ Metric.ball c R ↔ z ∈ Metric.ball (e c) R := by
    intro z
    rw [Metric.mem_ball, Metric.mem_ball]
    rw [← e.dist_map (e.symm z) c, e.apply_symm_apply]
  have hv : HarmonicOnNhd v (Metric.ball (e c) R) := by
    intro z hz
    exact harmonicAt_comp_linearIsometryEquiv e.symm (hu (e.symm z) ((hmem z).mpr hz))
  have hbv : ∀ z ∈ Metric.ball (e c) R, |v z| ≤ M := by
    intro z hz
    exact hbound (e.symm z) ((hmem z).mpr hz)
  have hmain := norm_gradient_le_of_harmonicOnNhd_ball_complex hR hv hbv
  have hdiff : DifferentiableAt ℝ u (e.symm (e c)) := by
    simpa only [e.symm_apply_apply] using
      (hu c (Metric.mem_ball_self hR)).1.differentiableAt (by norm_num)
  have hnorm := norm_fderiv_comp_linearIsometryEquiv (e := e.symm) (u := u) (x := e c) hdiff
  have hnorm' : ‖fderiv ℝ v (e c)‖ = ‖fderiv ℝ u c‖ := by
    simpa only [v, e.symm_apply_apply] using hnorm
  rw [norm_gradient_eq_norm_fderiv, ← hnorm']
  simpa only [norm_gradient_eq_norm_fderiv] using hmain

theorem norm_gradient_le_of_harmonicOnNhd_ball_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {u : E → ℝ} {c : E} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (Metric.ball c R))
    (hbound : ∀ z ∈ Metric.ball c R, |u z| ≤ M) :
    (∃ C : ℝ, 0 < C ∧ ‖gradient u c‖ ≤ C * M / R) ∧
      (Module.finrank ℝ E = 2 → ‖gradient u c‖ ≤ 8 * M / R) := by
  constructor
  · obtain ⟨ε, hε, C, hC, hboundC⟩ :=
      exists_pos_norm_fderiv_le_of_quadratic_laplacian_bound (V := E) (F := ℝ)
    refine ⟨C, hC, ?_⟩
    have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
    have hM : 0 ≤ M := (abs_nonneg (u c)).trans (hbound c hc)
    have hcd : ContDiffOn ℝ 2 u (Metric.ball c R) := hu.contDiffOn
    have hnorm : ∀ x ∈ Metric.ball c R, ‖u x‖ ≤ M := by
      intro x hx
      simpa only [Real.norm_eq_abs] using hbound x hx
    have hlap : ∀ x ∈ Metric.ball c R,
        ‖Laplacian.laplacian u x‖ ≤ (0 : ℝ) * ‖fderiv ℝ u x‖ ^ 2 := by
      intro x hx
      rw [(hu x hx).2.self_of_nhds]
      simp
    have hres := hboundC u c R 0 M hR le_rfl (by simpa using hε.le) hcd hnorm hlap
    rw [norm_gradient_eq_norm_fderiv, le_div_iff₀ hR]
    simpa only [mul_comm] using hres
  · intro h2
    exact norm_gradient_le_of_harmonicOnNhd_ball_of_finrank_two hR h2 hu hbound

end DifferentialGeometry.Analysis

end
