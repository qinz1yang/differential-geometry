import DifferentialGeometry.Geometry.MinimalSurface.Plateau.BoundaryRegularity
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.NoTransverseTransportR15T

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_lower_bound_of_injective_R8 (L : ℂ →L[ℝ] E) (hL : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℂ, c * ‖h‖ ≤ ‖L h‖ := by
  obtain ⟨K, hK0, hK⟩ :=
    (L : ℂ →ₗ[ℝ] E).exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK0', fun h => ?_⟩
  have h1 := hK.le_mul_dist h 0
  simp only [ContinuousLinearMap.coe_coe, map_zero, dist_zero_right] at h1
  rw [inv_mul_le_iff₀ hK0']
  linarith

theorem injOn_and_injective_fderiv_of_close_R8 {F : ℂ → E} {L : ℂ →L[ℝ] E} {c : ℝ}
    (hc : 0 < c) (hL : ∀ h : ℂ, c * ‖h‖ ≤ ‖L h‖) {K : Set ℂ} (hK : Convex ℝ K)
    (hd : ∀ ξ ∈ K, DifferentiableAt ℝ F ξ)
    (hclose : ∀ ξ ∈ K, ‖fderiv ℝ F ξ - L‖ ≤ c / 2) :
    InjOn F K ∧ ∀ ξ ∈ K, Function.Injective (fderiv ℝ F ξ) := by
  constructor
  · intro x hx y hy hxy
    have hG : ∀ ξ ∈ K, HasFDerivWithinAt (fun z => F z - L z) (fderiv ℝ F ξ - L) K ξ :=
      fun ξ hξ => ((hd ξ hξ).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
    have hmv := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hclose hx hy
    have hLxy : ‖L (y - x)‖ ≤ c / 2 * ‖y - x‖ := by
      have h2 : (F y - L y) - (F x - L x) = -(L (y - x)) := by
        rw [map_sub, ← hxy]
        abel
      rw [h2, norm_neg] at hmv
      exact hmv
    have h3 := hL (y - x)
    have hn : ‖y - x‖ ≤ 0 := by nlinarith [norm_nonneg (y - x)]
    have h4 : y - x = 0 := norm_le_zero_iff.mp hn
    exact (sub_eq_zero.mp h4).symm
  · intro ξ hξ a b hab
    have hD : fderiv ℝ F ξ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h1 : ‖L (a - b)‖ ≤ c / 2 * ‖a - b‖ := by
      have h2 : L (a - b) = (L - fderiv ℝ F ξ) (a - b) := by
        rw [sub_apply, hD, sub_zero]
      rw [h2]
      calc ‖(L - fderiv ℝ F ξ) (a - b)‖ ≤ ‖L - fderiv ℝ F ξ‖ * ‖a - b‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ c / 2 * ‖a - b‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            rw [norm_sub_rev]
            exact hclose ξ hξ
    have h3 := hL (a - b)
    have hn : ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a - b)]
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hn))

end Abstract

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedFDeriv_one_eq_R8 (f : ℂ → E) (x : ℂ) :
    iteratedFDeriv ℝ 1 f x = (continuousMultilinearCurryFin1 ℝ ℂ E).symm (fderiv ℝ f x) := by
  ext m
  simp only [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]

theorem tendstoUniformlyOn_comp_of_mapsTo_R8 {β : Type*} [UniformSpace β] {F : ℕ → ℂ → β}
    {f : ℂ → β} {S K : Set ℂ} {φ : ℂ → ℂ} (h : TendstoUniformlyOn F f atTop S)
    (hφ : MapsTo φ K S) :
    TendstoUniformlyOn (fun n x => F n (φ x)) (fun x => f (φ x)) atTop K :=
  fun u hu => (h u hu).mono fun _ hn x hx => hn (φ x) (hφ hx)

theorem tendstoUniformlyOn_fderiv_of_iteratedFDeriv_one_R8 {g : ℕ → ℂ → E} {g₀ : ℂ → E}
    {S : Set ℂ}
    (h : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 1 (g n)) (iteratedFDeriv ℝ 1 g₀)
      atTop S) :
    TendstoUniformlyOn (fun n x => fderiv ℝ (g n) x) (fun x => fderiv ℝ g₀ x) atTop S := by
  have h1 := (continuousMultilinearCurryFin1 ℝ ℂ E).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn h
  simpa only [iteratedFDeriv_one_eq_R8, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h1

theorem tendstoUniformlyOn_of_iteratedFDeriv_zero_R8 {g : ℕ → ℂ → E} {g₀ : ℂ → E}
    {S : Set ℂ}
    (h : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 0 (g n)) (iteratedFDeriv ℝ 0 g₀)
      atTop S) :
    TendstoUniformlyOn (fun n x => g n x) (fun x => g₀ x) atTop S := by
  have h1 := (continuousMultilinearCurryFin0 ℝ ℂ E).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn h
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h1

end Transfer

section Chart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem second_trim_c1_R8 {q : C(closedDisk, M)} {u : ℕ → C(closedDisk, M)} {s : ℝ}
    (hs0 : 0 < s) (hs : s < 1)
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc)
    (p : M) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ Metric.closedBall (0 : ℂ) 1 ∩
      (fun z => diskExtension q (s • z)) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source) :
    (∀ᶠ n in atTop, MapsTo (fun z => diskExtension (u n) (s • z)) K
      (extChartAt 𝓘(ℝ, E) p).source) ∧
    TendstoUniformlyOn (fun n z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) (s • z)))
      (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q (s • z))) atTop K ∧
    TendstoUniformlyOn
      (fun n z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) (s • w))) z)
      (fun z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (diskExtension q (s • w))) z)
      atTop K := by
  have hsK : IsCompact ((fun z : ℂ => s • z) '' K) := hK.image (continuous_const_smul s)
  have hmaps0 : MapsTo (fun z : ℂ => s • z) K ((fun z : ℂ => s • z) '' K) := mapsTo_image _ _
  have hsub : (fun z : ℂ => s • z) '' K ⊆
      Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, (hKs hz).2⟩
    have hz' : ‖z‖ ≤ 1 := by simpa using (hKs hz).1
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    nlinarith [norm_nonneg z]
  obtain ⟨hmaps, hk⟩ := hCk p _ hsK hsub
  clear hCk hKs hK hsub
  refine ⟨hmaps.mono fun n hn z hz => hn (hmaps0 hz), ?_, ?_⟩
  · exact tendstoUniformlyOn_comp_of_mapsTo_R8
      (tendstoUniformlyOn_of_iteratedFDeriv_zero_R8 (hk 0)) hmaps0
  · have h1 := tendstoUniformlyOn_comp_of_mapsTo_R8
      (tendstoUniformlyOn_fderiv_of_iteratedFDeriv_one_R8 (hk 1)) hmaps0
    have h2 := (uniformContinuous_const_smul s).comp_tendstoUniformlyOn h1
    convert h2 using 1
    · funext n z
      exact fderiv_comp_smul (f := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z))
        (x := z) s
    · funext z
      exact fderiv_comp_smul (f := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))
        (x := z) s

end Chart

section Local

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem injective_mfderiv_extChartAt_R8 {p y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) y) := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy
  rw [← he]
  exact e.injective

omit [FiniteDimensional ℝ E] in
theorem mdifferentiableAt_extChartAt_R8 {p y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) y :=
  ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := p) (n := ∞)).mdifferentiableOn
    (by simp)).mdifferentiableAt (by
      rw [← extChartAt_source 𝓘(ℝ, E) p]
      exact (isOpen_extChartAt_source p).mem_nhds hy)

omit [FiniteDimensional ℝ E] in
theorem fderiv_chart_comp_R8 {p : M} {f : ℂ → M} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z)
    (hz : f z ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (f w)) z =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (f z)).comp
        (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z) := by
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt_R8 hz) hf
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p ∘ f) z =
      fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (f w)) z := mfderiv_eq_fderiv
  exact h2.symm.trans h

omit [FiniteDimensional ℝ E] in
theorem exists_local_inj_rank_R8 {f₀ : ℂ → M} {f : ℕ → ℂ → M} {B : Set ℂ}
    (hBc : IsCompact B) (hBv : Convex ℝ B)
    (hf₀ : ∀ z ∈ B, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 f₀ z)
    (hfn : ∀ n, ∀ z ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f n) z)
    (hrank : ∀ z ∈ B, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f₀ z))
    (hC1 : ∀ (p : M) (K : Set ℂ), IsCompact K →
      K ⊆ B ∩ f₀ ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (f n) K (extChartAt 𝓘(ℝ, E) p).source) ∧
      TendstoUniformlyOn (fun n z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (f n w)) z)
        (fun z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (f₀ w)) z) atTop K)
    {z₀ : ℂ} (hz₀ : z₀ ∈ B) :
    ∃ ε > 0, ∀ᶠ n in atTop, InjOn (f n) (Metric.ball z₀ ε ∩ B) ∧
      ∀ ξ ∈ Metric.ball z₀ ε ∩ B, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f n) ξ) := by
  set p : M := f₀ z₀ with hp
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source p
  have hz₀src : f₀ z₀ ∈ φ.source := mem_extChartAt_source p
  have hf₀z : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 f₀ z₀ := hf₀ z₀ hz₀
  have hφsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ (f₀ z₀) := by
    refine ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := p) (n := 1)).contMDiffAt ?_)
    rw [← extChartAt_source 𝓘(ℝ, E) p]
    exact hsrc.mem_nhds hz₀src
  have hFd : ContDiffAt ℝ 1 (fun w => φ (f₀ w)) z₀ :=
    contMDiffAt_iff_contDiffAt.mp (hφsm.comp z₀ hf₀z)
  have hFcont : ContinuousAt (fderiv ℝ (fun w => φ (f₀ w))) z₀ :=
    (hFd.fderiv_right (m := 0) (by norm_num)).continuousAt
  set L : ℂ →L[ℝ] E := fderiv ℝ (fun w => φ (f₀ w)) z₀ with hL
  have hLinj : Function.Injective L := by
    rw [hL, fderiv_chart_comp_R8 (hf₀z.mdifferentiableAt (by norm_num)) hz₀src]
    exact (injective_mfderiv_extChartAt_R8 hz₀src).comp (hrank z₀ hz₀)
  obtain ⟨c, hc, hcL⟩ := exists_lower_bound_of_injective_R8 L hLinj
  obtain ⟨δ₁, hδ₁, hsrcball⟩ : ∃ δ₁ > 0, ∀ ξ ∈ Metric.ball z₀ δ₁, f₀ ξ ∈ φ.source :=
    Metric.eventually_nhds_iff_ball.mp
      (hf₀z.continuousAt.eventually_mem (hsrc.mem_nhds hz₀src))
  obtain ⟨δ₂, hδ₂, hderball⟩ := Metric.continuousAt_iff.mp hFcont (c / 4) (by positivity)
  set ε : ℝ := min δ₁ δ₂ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεδ₁ : ε < δ₁ := by have := min_le_left δ₁ δ₂; linarith [lt_min hδ₁ hδ₂]
  have hεδ₂ : ε < δ₂ := by have := min_le_right δ₁ δ₂; linarith [lt_min hδ₁ hδ₂]
  set K : Set ℂ := Metric.closedBall z₀ ε ∩ B with hK
  have hKc : IsCompact K := (isCompact_closedBall z₀ ε).inter_right hBc.isClosed
  have hKv : Convex ℝ K := (convex_closedBall z₀ ε).inter hBv
  have hKb : ∀ ξ ∈ K, ξ ∈ B ∧ dist ξ z₀ < δ₁ ∧ dist ξ z₀ < δ₂ := by
    intro ξ hξ
    have h1 : dist ξ z₀ ≤ ε := Metric.mem_closedBall.mp hξ.1
    exact ⟨hξ.2, h1.trans_lt hεδ₁, h1.trans_lt hεδ₂⟩
  have hKsub : K ⊆ B ∩ f₀ ⁻¹' φ.source := fun ξ hξ =>
    ⟨(hKb ξ hξ).1, hsrcball ξ (Metric.mem_ball.mpr (hKb ξ hξ).2.1)⟩
  obtain ⟨hmaps, hunif⟩ := hC1 p K hKc hKsub
  clear hC1 hf₀ hrank hBc hBv
  have hclose := Metric.tendstoUniformlyOn_iff.mp hunif (c / 4) (by positivity)
  refine ⟨ε, hεpos, ?_⟩
  filter_upwards [hmaps, hclose] with n hn1 hn2
  have hdiff : ∀ ξ ∈ K, DifferentiableAt ℝ (fun w => φ (f n w)) ξ := by
    intro ξ hξ
    have := (mdifferentiableAt_extChartAt_R8 (hn1 hξ)).comp ξ (hfn n ξ (hKb ξ hξ).1)
    exact mdifferentiableAt_iff_differentiableAt.mp this
  have hcl : ∀ ξ ∈ K, ‖fderiv ℝ (fun w => φ (f n w)) ξ - L‖ ≤ c / 2 := by
    intro ξ hξ
    have h1 := hn2 ξ hξ
    have h2 : dist (fderiv ℝ (fun w => φ (f₀ w)) ξ) L < c / 4 :=
      hderball (Metric.mem_ball.mpr (hKb ξ hξ).2.2)
    rw [dist_eq_norm] at h1 h2
    have h3 : fderiv ℝ (fun w => φ (f n w)) ξ - L =
        -(fderiv ℝ (fun w => φ (f₀ w)) ξ - fderiv ℝ (fun w => φ (f n w)) ξ) +
          (fderiv ℝ (fun w => φ (f₀ w)) ξ - L) := by abel
    rw [h3]
    calc _ ≤ ‖-(fderiv ℝ (fun w => φ (f₀ w)) ξ - fderiv ℝ (fun w => φ (f n w)) ξ)‖ +
          ‖fderiv ℝ (fun w => φ (f₀ w)) ξ - L‖ := norm_add_le _ _
      _ ≤ c / 2 := by rw [norm_neg]; linarith
  obtain ⟨hinjOn, hinjD⟩ := injOn_and_injective_fderiv_of_close_R8 hc hcL hKv hdiff hcl
  have hball : Metric.ball z₀ ε ∩ B ⊆ K := fun ξ hξ => ⟨Metric.ball_subset_closedBall hξ.1, hξ.2⟩
  refine ⟨fun a ha b hb hab => hinjOn (hball ha) (hball hb) (by simp only [hab]), ?_⟩
  intro ξ hξ
  have hξK := hball hξ
  have hchain := fderiv_chart_comp_R8 (hfn n ξ (hKb ξ hξK).1) (hn1 hξK)
  have hD := hinjD ξ hξK
  rw [hchain, ContinuousLinearMap.coe_comp] at hD
  exact hD.of_comp

omit [FiniteDimensional ℝ E] in
theorem exists_uniform_inj_rank_R8 {f₀ : ℂ → M} {f : ℕ → ℂ → M} {B : Set ℂ}
    (hBc : IsCompact B) (hBv : Convex ℝ B)
    (hf₀ : ∀ z ∈ B, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 f₀ z)
    (hfn : ∀ n, ∀ z ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f n) z)
    (hrank : ∀ z ∈ B, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f₀ z))
    (hC1 : ∀ (p : M) (K : Set ℂ), IsCompact K →
      K ⊆ B ∩ f₀ ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (f n) K (extChartAt 𝓘(ℝ, E) p).source) ∧
      TendstoUniformlyOn (fun n z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (f n w)) z)
        (fun z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (f₀ w)) z) atTop K) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      (∀ z ∈ B, ∀ w ∈ B, dist z w < δ → f n z = f n w → z = w) ∧
      ∀ ξ ∈ B, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f n) ξ) := by
  choose! ε hε hev using fun z₀ (hz₀ : z₀ ∈ B) =>
    exists_local_inj_rank_R8 hBc hBv hf₀ hfn hrank hC1 hz₀
  clear hC1 hf₀ hfn hrank hBv
  obtain ⟨t, htB, hcover⟩ := hBc.elim_nhds_subcover (fun z => Metric.ball z (ε z))
    (fun z hz => Metric.ball_mem_nhds z (hε z hz))
  have hevt : ∀ᶠ n in atTop, ∀ z ∈ t, InjOn (f n) (Metric.ball z (ε z) ∩ B) ∧
      ∀ ξ ∈ Metric.ball z (ε z) ∩ B, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f n) ξ) :=
    (Filter.eventually_all_finset t).mpr fun z hz => hev z (htB z hz)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := B) (ι := t)
    (c := fun i : t => Metric.ball (i : ℂ) (ε i)) hBc (fun _ => Metric.isOpen_ball) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ : ∃ i ∈ t, x ∈ Metric.ball i (ε i) := by simpa using hcover hx
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
  refine ⟨δ, hδ, hevt.mono fun n hn => ⟨?_, ?_⟩⟩
  · intro z hz w hw hzw hfe
    obtain ⟨i, hi⟩ := hleb z hz
    have hzi : z ∈ Metric.ball (i : ℂ) (ε i) := hi (Metric.mem_ball_self hδ)
    have hwi : w ∈ Metric.ball (i : ℂ) (ε i) := hi (by
      rw [Metric.mem_ball, dist_comm]
      exact hzw)
    exact (hn i i.2).1 ⟨hzi, hz⟩ ⟨hwi, hw⟩ hfe
  · intro ξ hξ
    obtain ⟨i, hi, hξi⟩ : ∃ i ∈ t, ξ ∈ Metric.ball i (ε i) := by simpa using hcover hξ
    exact (hn i hi).2 ξ ⟨hξi, hξ⟩

end Local

section Dist

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuous_riemannianEDistOf_prod_R8 (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous (fun p : M × M => riemannianEDistOf G p.1 p.2) := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  have : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  exact continuous_fst.edist continuous_snd

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eq_of_riemannianEDistOf_eq_zero_R8 (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x y : M}
    (h : riemannianEDistOf G x y = 0) : x = y := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  have : RegularSpace M := inferInstance
  have : T3Space M := inferInstance
  let em : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  have hedist : @edist M em.toEDist x y = 0 := h
  exact em.eq_of_edist_eq_zero hedist

theorem exists_pos_lower_bound_edist_R8 (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {B : Set ℂ}
    {f : ℂ → M} (hf : ContinuousOn f B) {S : Set (ℂ × ℂ)} (hS : IsCompact S)
    (hSB : S ⊆ B ×ˢ B) (hne : ∀ p ∈ S, f p.1 ≠ f p.2) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ p ∈ S, η ≤ riemannianEDistOf G (f p.1) (f p.2) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, one_pos, by simp⟩
  have hcont : ContinuousOn (fun p : ℂ × ℂ => riemannianEDistOf G (f p.1) (f p.2)) S :=
    (continuous_riemannianEDistOf_prod_R8 G).comp_continuousOn
      ((hf.comp continuousOn_fst fun p hp => (hSB hp).1).prodMk
        (hf.comp continuousOn_snd fun p hp => (hSB hp).2))
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hSne hcont
  refine ⟨riemannianEDistOf G (f p₀.1) (f p₀.2), ?_, fun p hp => isMinOn_iff.mp hmin p hp⟩
  rw [pos_iff_ne_zero]
  intro h0
  exact hne p₀ hp₀ (eq_of_riemannianEDistOf_eq_zero_R8 G h0)

end Dist

section Disk

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem smul_mem_ball_R8 {s : ℝ} (hs0 : 0 < s) (hs : s < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : s • z ∈ Metric.ball (0 : ℂ) 1 := by
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  nlinarith [norm_nonneg z]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem contMDiffAt_scaled_R8 {q : C(closedDisk, M)}
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q) (Metric.ball (0 : ℂ) 1))
    {s : ℝ} (hs0 : 0 < s) (hs : s < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun w : ℂ => diskExtension q (s • w)) z := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q) (s • z) :=
    hq.contMDiffAt (Metric.isOpen_ball.mem_nhds (smul_mem_ball_R8 hs0 hs hz))
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => s • w) z :=
    (contDiff_const_smul s).contMDiff.contMDiffAt
  exact h1.comp z h2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem mfderiv_comp_smul_R8 {f : ℂ → M} {r : ℝ} {x : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (r • x)) :
    (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => f (r • w)) x) =
      (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (r • x)).comp
        (r • ContinuousLinearMap.id ℝ ℂ) := by
  have hS : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => r • z) x
      (r • ContinuousLinearMap.id ℝ ℂ) :=
    ((hasFDerivAt_id x).const_smul r).hasMFDerivAt
  exact (hf.hasMFDerivAt.comp x hS).mfderiv

omit [FiniteDimensional ℝ E] in
theorem injective_comp_smul_R8 {r : ℝ} (hr : r ≠ 0) {A : ℂ →L[ℝ] E} (hA : Function.Injective A) :
    Function.Injective (A.comp (r • ContinuousLinearMap.id ℝ ℂ)) := by
  intro a b hab
  have hab' : A (r • a) = A (r • b) := by
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hab
    exact hab
  exact smul_right_injective ℂ hr (hA hab')

omit [FiniteDimensional ℝ E] in
theorem second_trim_near_rank_R8
    {q : C(closedDisk, M)} {u : ℕ → C(closedDisk, M)} {s : ℝ} (hs0 : 0 < s) (hs : s < 1)
    (hqs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q) (Metric.ball (0 : ℂ) 1))
    (hus : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (u n)) (Metric.ball (0 : ℂ) 1))
    (hqrank : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1, dist z w < δ →
        diskExtension (u n) (s • z) = diskExtension (u n) (s • w) → z = w) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension (u n) (s • w)) z) := by
  have hBc : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hBv : Convex ℝ (Metric.closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have hf₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (fun w : ℂ => diskExtension q (s • w)) z :=
    fun z hz => (contMDiffAt_scaled_R8 hqs hs0 hs hz).of_le (by simp)
  have hfn : ∀ n, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension (u n) (s • w)) z :=
    fun n z hz => (contMDiffAt_scaled_R8 (hus n) hs0 hs hz).mdifferentiableAt (by simp)
  have hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension q (s • w)) z) := by
    intro z hz
    have hqd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (s • z) :=
      (hqs.contMDiffAt (Metric.isOpen_ball.mem_nhds (smul_mem_ball_R8 hs0 hs hz))
        ).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_smul_R8 hqd
    have h2 := injective_comp_smul_R8 hs0.ne'
      (hqrank (s • z) (smul_mem_ball_R8 hs0 hs hz))
    intro a b hab
    apply h2
    have h3 := congrArg (fun L : ℂ →L[ℝ] E => L a) h1
    have h4 := congrArg (fun L : ℂ →L[ℝ] E => L b) h1
    exact (h3.symm.trans (hab.trans h4))
  have hC1 : ∀ (p : M) (K : Set ℂ), IsCompact K →
      K ⊆ Metric.closedBall (0 : ℂ) 1 ∩
        (fun w : ℂ => diskExtension q (s • w)) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (fun w : ℂ => diskExtension (u n) (s • w)) K
        (extChartAt 𝓘(ℝ, E) p).source) ∧
      TendstoUniformlyOn
        (fun n z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) (s • w))) z)
        (fun z => fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (diskExtension q (s • w))) z)
        atTop K :=
    fun p K hK hKs => let h := second_trim_c1_R8 hs0 hs hCk p hK hKs; ⟨h.1, h.2.2⟩
  clear hqs hus hqrank hCk
  exact exists_uniform_inj_rank_R8 hBc hBv hf₀ hfn hrank hC1

theorem second_trim_rank_collar_core_R8 [T2Space M]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {q : C(closedDisk, M)} {u : ℕ → C(closedDisk, M)}
    {ρ₁ s : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁s : ρ₁ < s) (hs : s < 1)
    (hqs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q) (Metric.ball (0 : ℂ) 1))
    (hus : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (u n)) (Metric.ball (0 : ℂ) 1))
    (hqrank : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    (hqcol : ∀ z w : closedDisk, ρ₁ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hC0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ z, riemannianEDistOf G (u n z) (q z) < ε)
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc) :
    ∃ μ : ℝ, μ < 1 ∧ ∀ᶠ n in atTop,
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension (u n) (s • w)) z)) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1, μ < ‖z‖ →
        diskExtension (u n) (s • z) = diskExtension (u n) (s • w) → z = w := by
  have hs0 : 0 < s := hρ₁.trans hρ₁s
  obtain ⟨δ, hδ, hnear⟩ := second_trim_near_rank_R8 hs0 hs hqs hus hqrank hCk
  clear hCk hus hqrank
  have hBc : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hρs : ρ₁ / s < 1 := (div_lt_one hs0).mpr hρ₁s
  set μ : ℝ := (ρ₁ / s + 1) / 2 with hμ
  have hμ1 : μ < 1 := add_div_two_lt_right.mpr hρs
  have hμρ : ρ₁ < s * μ := by
    have h1 : ρ₁ / s < μ := left_lt_add_div_two.mpr hρs
    calc ρ₁ < μ * s := (div_lt_iff₀ hs0).mp h1
      _ = s * μ := mul_comm _ _
  have hlimcol : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      μ ≤ ‖z‖ → diskExtension q (s • z) = diskExtension q (s • w) → z = w := by
    intro z hz w hw hμz hzw
    have hzs := Metric.ball_subset_closedBall (smul_mem_ball_R8 hs0 hs hz)
    have hws := Metric.ball_subset_closedBall (smul_mem_ball_R8 hs0 hs hw)
    have hcol := hqcol ⟨s • z, hzs⟩ ⟨s • w, hws⟩ (by
      change ρ₁ < ‖s • z‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      exact hμρ.trans_le (mul_le_mul_of_nonneg_left hμz hs0.le)) (by
      exact (diskExtension_coe q ⟨s • z, hzs⟩).symm.trans
        (hzw.trans (diskExtension_coe q ⟨s • w, hws⟩)))
    exact smul_right_injective ℂ hs0.ne' (congrArg Subtype.val hcol)
  clear hqcol
  let S : Set (ℂ × ℂ) := (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) ∩
    ({p | μ ≤ ‖p.1‖} ∩ {p | δ ≤ ‖p.1 - p.2‖})
  have hSc : IsCompact S := (hBc.prod hBc).inter_right
    ((isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd))))
  have hf₀cont : ContinuousOn (fun w : ℂ => diskExtension q (s • w))
      (Metric.closedBall (0 : ℂ) 1) := fun z hz =>
    (contMDiffAt_scaled_R8 hqs hs0 hs hz).continuousAt.continuousWithinAt
  have hne : ∀ p ∈ S, diskExtension q (s • p.1) ≠ diskExtension q (s • p.2) := by
    rintro ⟨z, w⟩ ⟨⟨hz, hw⟩, hμz, hδzw⟩ hfeq
    have hzw := hlimcol z hz w hw hμz hfeq
    have : δ ≤ ‖z - w‖ := hδzw
    rw [hzw, sub_self, norm_zero] at this
    exact absurd hδ (not_lt.mpr this)
  obtain ⟨η, hη, hηlow⟩ := exists_pos_lower_bound_edist_R8 G hf₀cont hSc
    Set.inter_subset_left hne
  have hεpos : 0 < min η 1 / 2 :=
    ENNReal.div_pos (ne_of_gt (lt_min hη one_pos)) ENNReal.ofNat_ne_top
  refine ⟨μ, hμ1, ?_⟩
  filter_upwards [hnear, hC0 _ hεpos] with n hn1 hn2
  refine ⟨hn1.2, ?_⟩
  intro z hz w hw hμz hfeq
  by_cases hdist : dist z w < δ
  · exact hn1.1 z hz w hw hdist hfeq
  · exfalso
    have hmem : (z, w) ∈ S :=
      ⟨⟨hz, hw⟩, hμz.le, by
        change δ ≤ ‖z - w‖
        simpa only [dist_eq_norm] using not_lt.mp hdist⟩
    have hlow := hηlow (z, w) hmem
    have hzs := Metric.ball_subset_closedBall (smul_mem_ball_R8 hs0 hs hz)
    have hws := Metric.ball_subset_closedBall (smul_mem_ball_R8 hs0 hs hw)
    have hc1 : riemannianEDistOf G (diskExtension q (s • z)) (diskExtension (u n) (s • w)) <
        min η 1 / 2 := by
      calc
        _ = riemannianEDistOf G (diskExtension (u n) (s • z)) (diskExtension q (s • z)) :=
          (congrArg (riemannianEDistOf G (diskExtension q (s • z))) hfeq.symm).trans
            (riemannianEDistOf_comm G _ _)
        _ = riemannianEDistOf G (u n ⟨s • z, hzs⟩) (q ⟨s • z, hzs⟩) :=
          congrArg₂ (riemannianEDistOf G) (diskExtension_coe (u n) ⟨s • z, hzs⟩)
            (diskExtension_coe q ⟨s • z, hzs⟩)
        _ < _ := hn2 _
    have hc2 : riemannianEDistOf G (diskExtension (u n) (s • w)) (diskExtension q (s • w)) <
        min η 1 / 2 :=
      lt_of_eq_of_lt
        (congrArg₂ (riemannianEDistOf G) (diskExtension_coe (u n) ⟨s • w, hws⟩)
          (diskExtension_coe q ⟨s • w, hws⟩)) (hn2 _)
    have htri := (riemannianEDistOf_triangle G (diskExtension q (s • z))
      (diskExtension (u n) (s • w)) (diskExtension q (s • w)))
    have hlt : riemannianEDistOf G (diskExtension q (s • z)) (diskExtension q (s • w)) <
        min η 1 := by
      calc _ ≤ _ := htri
        _ < min η 1 / 2 + min η 1 / 2 := ENNReal.add_lt_add hc1 hc2
        _ = min η 1 := ENNReal.add_halves _
    exact absurd (lt_of_le_of_lt hlow hlt) (not_lt.mpr (min_le_left _ _))

omit [FiniteDimensional ℝ E] in
theorem second_trim_rank_R8
    {q : C(closedDisk, M)} {u : ℕ → C(closedDisk, M)} {s : ℝ} (hs0 : 0 < s) (hs : s < 1)
    (hqs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q) (Metric.ball (0 : ℂ) 1))
    (hus : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (u n)) (Metric.ball (0 : ℂ) 1))
    (hqrank : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc) :
    ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension (u n) (s • w)) z) := by
  obtain ⟨_, _, h⟩ := second_trim_near_rank_R8 hs0 hs hqs hus hqrank hCk
  exact h.mono fun _ hn => hn.2

theorem second_trim_collar_R8 [T2Space M]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {q : C(closedDisk, M)} {u : ℕ → C(closedDisk, M)}
    {ρ₁ s : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁s : ρ₁ < s) (hs : s < 1)
    (hqs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q) (Metric.ball (0 : ℂ) 1))
    (hus : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (u n)) (Metric.ball (0 : ℂ) 1))
    (hqrank : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    (hqcol : ∀ z w : closedDisk, ρ₁ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hC0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ z, riemannianEDistOf G (u n z) (q z) < ε)
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc) :
    ∃ μ : ℝ, μ < 1 ∧ ∀ᶠ n in atTop, ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ →
      affineSubdisk (u n) 0 s z = affineSubdisk (u n) 0 s w → z = w := by
  obtain ⟨μ, hμ, h⟩ := second_trim_rank_collar_core_R8 (G := G) hρ₁ hρ₁s hs hqs hus hqrank
    hqcol hC0 hCk
  refine ⟨μ, hμ, h.mono fun n hn z w hμz hzw => ?_⟩
  apply Subtype.ext
  refine hn.2 z z.property w w.property hμz ?_
  change diskExtension (u n) (0 + s • (z : ℂ)) = diskExtension (u n) (0 + s • (w : ℂ)) at hzw
  simpa only [zero_add] using hzw

end Disk

section Trace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem isSmoothEmbeddedLoop_trim_R8 [T2Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {s : ℝ}
    (hs0 : 0 < s) (hs : s < 1)
    (hrank : ∀ z : ℂ, ‖z‖ = 1 → Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension u (s • w)) z))
    (hbd : ∀ z w : closedDisk, ‖(z : ℂ)‖ = 1 →
      affineSubdisk u 0 s z = affineSubdisk u 0 s w → z = w) :
    IsSmoothEmbeddedLoop (E := E) (diskTrace (affineSubdisk u 0 s)) := by
  have hinside : ‖(0 : ℂ)‖ + s < 1 := by simpa using hs
  have hExt := hu.smoothDiskExtension_affineSubdisk 0 s hs0.le hinside
  let d : C(closedDisk, M) := affineSubdisk u 0 s
  have hbInj : Function.Injective (diskTrace d) := by
    intro θ η hθη
    have h1 : d (diskBoundary θ) = d (diskBoundary η) := hθη
    have h2 := hbd (diskBoundary θ) (diskBoundary η) (Circle.norm_coe _) h1
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    change (diskBoundary θ : ℂ) = (diskBoundary η : ℂ)
    exact congrArg Subtype.val h2
  refine ⟨hExt.smoothUpToBoundary.trace,
    ((diskTrace d).continuous.isClosedEmbedding hbInj).isEmbedding, ?_⟩
  intro t
  let β : ℝ → ℂ := fun τ => circleMap 0 1 (2 * Real.pi * τ)
  have hβnorm : ∀ τ : ℝ, ‖β τ‖ = 1 := by
    intro τ
    simp only [β, circleMap, zero_add, norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp
  have hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ β :=
    ((contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)).contMDiff
  have hθ : HasDerivAt (fun τ : ℝ => 2 * Real.pi * τ) (2 * Real.pi) t := by
    simpa only [mul_one, id_eq] using! (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hβder : HasDerivAt β
      ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t) * Complex.I)) t := by
    simpa only [Function.comp_def, β] using
      (hasDerivAt_circleMap 0 1 (2 * Real.pi * t)).scomp t hθ
  have hβnonzero : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) β t 1 ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ β t 1 ≠ 0
    rw [fderiv_eq_smul_deriv, one_smul, hβder.deriv]
    apply smul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    apply mul_ne_zero _ Complex.I_ne_zero
    simp only [circleMap, zero_add]
    exact mul_ne_zero one_ne_zero (Complex.exp_ne_zero _)
  have htrace' : (fun τ : ℝ => diskTrace d (τ : loopCircle)) =
      (fun w : ℂ => diskExtension u (s • w)) ∘ β := by
    funext τ
    change diskExtension u (0 + s • (diskBoundary (τ : loopCircle) : ℂ)) = _
    rw [diskBoundary_coe]
    simp only [Function.comp_apply, β, circleMap, Complex.real_smul, zero_add, Complex.ofReal_one,
      one_mul]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension u (s • w)) (β t) :=
    (contMDiffAt_scaled_R8 hu.smoothInterior hs0 hs
      (by simpa using (hβnorm t).le)).mdifferentiableAt (by simp)
  have hβdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) β t := hβ.mdifferentiable (by simp) t
  rw [htrace', mfderiv_comp t hfd hβdiff]
  intro hzero
  apply hβnonzero
  apply hrank (β t) (hβnorm t)
  let Df : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension u (s • w)) (β t)
  let Dβ : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) β t
  change Df (Dβ 1) = Df 0
  rw [map_zero]
  have hzeroE := congrArg
    (fun v : TangentSpace 𝓘(ℝ, E) (diskTrace d (t : loopCircle)) => (show E from v)) hzero
  change Df (Dβ 1) = 0 at hzeroE
  exact hzeroE

theorem isMorreyDisk_trim_R8 [T3Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ : freeLoop M} (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) (hd : Module.finrank ℝ E = 3)
    {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u) {s : ℝ} (hs0 : 0 < s) (hs : s < 1)
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun τ : ℝ => diskTrace (affineSubdisk u 0 s) (τ : loopCircle)) t 1 ≠ 0) :
    IsMorreyDisk g (diskTrace (affineSubdisk u 0 s)) (affineSubdisk u 0 s) := by
  obtain ⟨U, hU⟩ := IsMorreyDisk.exists_smooth_extension g hd hΓ hu
  obtain ⟨L, hL⟩ := hU.lipschitz g
  exact hu.affineSubdisk hL 0 s hs0 (by simpa using hs) himm

theorem second_trim_own_trace_minimal_R8 [T3Space M]
    {Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M}
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) (hd : Module.finrank ℝ E = 3)
    {u : ℕ → C(closedDisk, M)} (hu : ∀ n, IsMorreyDisk (Gn n) Γ (u n)) {s : ℝ}
    (hs0 : 0 < s) (hs : s < 1)
    (hrank : ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension (u n) (s • w)) z))
    {μ : ℝ} (hμ : μ < 1)
    (hcol : ∀ᶠ n in atTop, ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ →
      affineSubdisk (u n) 0 s z = affineSubdisk (u n) 0 s w → z = w) :
    ∀ᶠ n in atTop, IsSmoothEmbeddedLoop (E := E) (diskTrace (affineSubdisk (u n) 0 s)) ∧
      IsMorreyDisk (Gn n) (diskTrace (affineSubdisk (u n) 0 s)) (affineSubdisk (u n) 0 s) := by
  filter_upwards [hrank, hcol] with n h1 h2
  have hloop := isSmoothEmbeddedLoop_trim_R8 (hu n) hs0 hs
    (fun z hz => h1 z (mem_closedBall_zero_iff.mpr hz.le))
    (fun z w hz hzw => h2 z w (by rw [hz]; exact hμ) hzw)
  exact ⟨hloop, isMorreyDisk_trim_R8 hΓ hd (hu n) hs0 hs hloop.immersed⟩

end Trace

section Package

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem second_trim_regular_collar_R8 [T3Space M]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ : freeLoop M} (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) (hd : Module.finrank ℝ E = 3)
    {q : C(closedDisk, M)} (hq : IsMorreyDisk G Γ q)
    (hqrank : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    {ρ₁ s : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁s : ρ₁ < s) (hs : s < 1)
    (hqcol : ∀ z w : closedDisk, ρ₁ < ‖(z : ℂ)‖ → q z = q w → z = w)
    {u : ℕ → C(closedDisk, M)} (hu : ∀ n, IsMorreyDisk (Gn n) Γ (u n))
    (hC0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ z, riemannianEDistOf G (u n z) (q z) < ε)
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc) :
    ∃ μ : ℝ, μ < 1 ∧ ∀ᶠ n in atTop,
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => diskExtension (u n) (s • w)) z)) ∧
      (∀ z w : closedDisk, μ < ‖(z : ℂ)‖ →
        affineSubdisk (u n) 0 s z = affineSubdisk (u n) 0 s w → z = w) ∧
      IsSmoothEmbeddedLoop (E := E) (diskTrace (affineSubdisk (u n) 0 s)) ∧
      IsMorreyDisk (Gn n) (diskTrace (affineSubdisk (u n) 0 s)) (affineSubdisk (u n) 0 s) := by
  have hs0 : 0 < s := hρ₁.trans hρ₁s
  obtain ⟨μ, hμ, hcol⟩ := second_trim_collar_R8 (G := G) hρ₁ hρ₁s hs hq.smoothInterior
    (fun n => (hu n).smoothInterior) hqrank hqcol hC0 hCk
  have hrank := second_trim_rank_R8 hs0 hs hq.smoothInterior (fun n => (hu n).smoothInterior)
    hqrank hCk
  have hown := second_trim_own_trace_minimal_R8 hΓ hd hu hs0 hs hrank hμ hcol
  refine ⟨μ, hμ, ?_⟩
  filter_upwards [hrank, hcol, hown] with n h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem second_trim_c1_data_R8 {q : C(closedDisk, M)} {u : ℕ → C(closedDisk, M)} {s : ℝ}
    (hs0 : 0 < s) (hs : s < 1)
    (hqs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q) (Metric.ball (0 : ℂ) 1))
    (hus : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (u n)) (Metric.ball (0 : ℂ) 1))
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc) :
    (∀ n, MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z : ℂ => diskExtension (u n) (s • z))
      (Metric.ball (0 : ℂ) 1)) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension (affineSubdisk q 0 s))
      (Metric.ball (0 : ℂ) 1) ∧
    (∀ p : M, ∀ x ∈ Metric.ball (0 : ℂ) 1,
      diskExtension (affineSubdisk q 0 s) x ∈ (extChartAt 𝓘(ℝ, E) p).source →
      Tendsto (fun n => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) (s • x))) atTop
        (𝓝 (extChartAt 𝓘(ℝ, E) p (diskExtension (affineSubdisk q 0 s) x)))) ∧
    (∀ p : M, ∀ K : Set ℂ, IsCompact K →
      K ⊆ Metric.ball (0 : ℂ) 1 ∩
        diskExtension (affineSubdisk q 0 s) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      ∀ᶠ n in atTop, MapsTo (fun z : ℂ => diskExtension (u n) (s • z)) K
        (extChartAt 𝓘(ℝ, E) p).source) ∧
    ∀ p : M, ∀ K : Set ℂ, IsCompact K →
      K ⊆ Metric.ball (0 : ℂ) 1 ∩
        diskExtension (affineSubdisk q 0 s) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      TendstoUniformlyOn
        (fun n x => fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) (s • z))) x)
        (fun x => fderiv ℝ
          (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (affineSubdisk q 0 s) z)) x)
        atTop K := by
  have hball : ∀ x ∈ Metric.ball (0 : ℂ) 1, x ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun x hx => Metric.ball_subset_closedBall hx
  have hval_eq : ∀ x ∈ Metric.ball (0 : ℂ) 1,
      diskExtension (affineSubdisk q 0 s) x = diskExtension q (s • x) :=
    fun x hx => diskExtension_affineSubdisk_zero_apply_R15T q s hx
  have hKconv : ∀ (p : M) (K : Set ℂ),
      K ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension (affineSubdisk q 0 s) ⁻¹'
        (extChartAt 𝓘(ℝ, E) p).source →
      K ⊆ Metric.closedBall (0 : ℂ) 1 ∩
        (fun z => diskExtension q (s • z)) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source := by
    intro p K hK x hx
    refine ⟨hball x (hK hx).1, ?_⟩
    have := (hK hx).2
    simp only [mem_preimage] at this ⊢
    rwa [hval_eq x (hK hx).1] at this
  refine ⟨fun n x hx => ?_, ?_, fun p x hx hxs => ?_, fun p K hK hKs => ?_,
    fun p K hK hKs => ?_⟩
  · exact ((contMDiffAt_scaled_R8 (hus n) hs0 hs (hball x hx)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  · intro x hx
    have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (fun w : ℂ => diskExtension q (s • w)) x :=
      (contMDiffAt_scaled_R8 hqs hs0 hs (hball x hx)).of_le (by simp)
    refine (hsm.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw using hval_eq w hw
  · have hK1 : IsCompact ({x} : Set ℂ) := isCompact_singleton
    have hsub : ({x} : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) 1 ∩
        (fun z => diskExtension q (s • z)) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      refine ⟨hball x hx, ?_⟩
      simp only [mem_preimage]
      rwa [hval_eq x hx] at hxs
    have h := (second_trim_c1_R8 hs0 hs hCk p hK1 hsub).2.1
    rw [hval_eq x hx]
    exact h.tendsto_at (Set.mem_singleton x)
  · exact (second_trim_c1_R8 hs0 hs hCk p hK (hKconv p K hKs)).1
  · have h := (second_trim_c1_R8 hs0 hs hCk p hK (hKconv p K hKs)).2.2
    refine h.congr_right fun x hx => ?_
    have hx1 : x ∈ Metric.ball (0 : ℂ) 1 := (hKs hx).1
    have hev : (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (affineSubdisk q 0 s) z)) =ᶠ[𝓝 x]
        fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q (s • z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx1] with w hw
      rw [hval_eq w hw]
    exact (hev.fderiv_eq).symm

end Package

end DifferentialGeometry.Geometry
