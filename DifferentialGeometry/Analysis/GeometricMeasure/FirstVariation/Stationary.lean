/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.DeformationIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

namespace Varifold

variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

theorem exists_contDiff_approx_test_field_fderiv
    (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hU : IsOpen U)
    (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) (hXU : tsupport X ⊆ U) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin N)))
      (Y : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsCompact K ∧ K ⊆ U ∧ tsupport X ⊆ K ∧
      (∀ k, ContDiff ℝ (∞ : ℕ∞ω) (Y k) ∧ HasCompactSupport (Y k) ∧ tsupport (Y k) ⊆ K) ∧
      TendstoUniformly (fun k ↦ fderiv ℝ (Y k)) (fderiv ℝ X) atTop := by
  obtain ⟨δ, hδ, hδU⟩ := hXc.exists_cthickening_subset_open hU hXU
  set r : ℕ → ℝ := fun k ↦ δ / (k + 2) with hrdef
  have hr : ∀ k, 0 < r k := fun k ↦ by simp only [hrdef]; positivity
  have hrδ : ∀ k, r k < δ := fun k ↦ by
    simp only [hrdef]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun k ↦
    ⟨r k / 2, r k, half_pos (hr k), half_lt_self (hr k)⟩
  set ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k ↦ (φ k).normed volume with hψdef
  have hψsupp : ∀ k, Function.support (ψ k) = ball 0 (r k) := fun k ↦ by
    simp only [hψdef]
    exact (φ k).support_normed_eq
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k ↦ by
    simp only [hψdef]
    exact (φ k).hasCompactSupport_normed
  have hψnn : ∀ k x, 0 ≤ ψ k x := fun k x ↦ by
    simp only [hψdef]
    exact (φ k).nonneg_normed x
  have hψ1 : ∀ k, ∫ x, ψ k x = 1 := fun k ↦ by
    simp only [hψdef]
    exact (φ k).integral_normed
  have hψsmooth : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k ↦ by
    simp only [hψdef]
    exact (φ k).contDiff_normed
  set Y : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun k ↦
    convolution (ψ k) X (ContinuousLinearMap.lsmul ℝ ℝ) volume with hYdef
  refine ⟨cthickening δ (tsupport X), Y, hXc.cthickening, hδU, self_subset_cthickening _,
    fun k ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hψc k).contDiff_convolution_left _ (hψsmooth k) hX.continuous.locallyIntegrable
  · exact (hψc k).convolution _ hXc
  · apply closure_minimal _ isClosed_cthickening
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hψsupp, mem_ball_zero_iff] at ha
    refine mem_cthickening_of_dist_le _ b δ _ (subset_tsupport _ hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (ha.trans (hrδ k)).le
  · rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hDX : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
    have huc : UniformContinuous (fderiv ℝ X) :=
      (hXc.fderiv ℝ).uniformContinuous_of_continuous hDX
    obtain ⟨ρ, hρ, hρη⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (half_pos hη)
    obtain ⟨M, hM⟩ := exists_nat_gt (δ / ρ)
    have hev : ∀ᶠ k in atTop, r k < ρ := by
      refine eventually_atTop.mpr ⟨M, fun k hk ↦ ?_⟩
      simp only [hrdef]
      rw [div_lt_iff₀ (by positivity)]
      have hkM : (M : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_lt_iff₀ hρ] at hM
      nlinarith
    have hpre : (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).precompR
          (EuclideanSpace ℝ (Fin N)) = ContinuousLinearMap.lsmul ℝ ℝ := by
      ext c A v
      simp
    filter_upwards [hev] with k hk x
    have hderiv : fderiv ℝ (Y k) x =
        convolution (ψ k) (fderiv ℝ X) (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
      rw [hYdef, (hXc.hasFDerivAt_convolution_right _
        (hψsmooth k).continuous.locallyIntegrable hX x).fderiv, hpre]
    rw [hderiv, dist_comm]
    calc dist (convolution (ψ k) (fderiv ℝ X) (ContinuousLinearMap.lsmul ℝ ℝ) volume x)
          (fderiv ℝ X x) ≤ η / 2 :=
        dist_convolution_le (half_pos hη).le (hψsupp k).le (hψnn k) (hψ1 k)
          hDX.aestronglyMeasurable fun y hy ↦ (hρη ((mem_ball.mp hy).trans hk)).le
      _ < η := half_lt_self hη

theorem tendsto_integral_tangentialDivergence_of_tendstoUniformly_fderiv
    (V : Varifold n U) (K : Set (EuclideanSpace ℝ (Fin N)))
    (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hK : IsCompact K) (hKU : K ⊆ U) (hX : ContDiff ℝ 1 X) (hXK : tsupport X ⊆ K)
    (hY : ∀ k, ContDiff ℝ 1 (Y k) ∧ tsupport (Y k) ⊆ K)
    (hconv : TendstoUniformly (fun k ↦ fderiv ℝ (Y k)) (fderiv ℝ X) atTop) :
    Tendsto (fun k ↦ V.firstVariation (Y k)) atTop (𝓝 (V.firstVariation X)) := by
  set d : ℝ := (N : ℝ) with hddef
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have htrace : ∀ A P : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
      ‖P‖ ≤ 1 → |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (A.comp P).toLinearMap| ≤
        d * ‖A‖ := by
    intro A P hP
    set b := EuclideanSpace.basisFun (Fin N) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    calc |∑ i, inner ℝ (b i) ((A.comp P).toLinearMap (b i))|
        ≤ ∑ i, |inner ℝ (b i) ((A.comp P).toLinearMap (b i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ‖A‖ := by
          gcongr with i
          have hb : ‖b i‖ = 1 := b.orthonormal.1 i
          calc |inner ℝ (b i) ((A.comp P).toLinearMap (b i))|
              ≤ ‖b i‖ * ‖(A.comp P) (b i)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖b i‖ * (‖A.comp P‖ * ‖b i‖) := by gcongr; exact (A.comp P).le_opNorm (b i)
            _ = ‖A.comp P‖ := by rw [hb]; ring
            _ ≤ ‖A‖ * ‖P‖ := A.opNorm_comp_le P
            _ ≤ ‖A‖ * 1 := by gcongr
            _ = ‖A‖ := mul_one _
      _ = d * ‖A‖ := by simp [d]
  have hmeas : ∀ Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 Z →
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)) ↦ tangentialDivergence Z z.1 z.2) V.toMeasure := by
    intro Z hZ
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)) ↦ tangentialDivergence Z z.1 z.2) :=
      continuous_tangentialDivergence hZ
    exact h1.aestronglyMeasurable
  have hbound : ∀ (Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))),
      |tangentialDivergence Z z.1 z.2| ≤ d * ‖fderiv ℝ Z z.1‖ := fun Z z ↦
    htrace _ _ (Submodule.starProjection_norm_le _)
  have hvan : ∀ Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), tsupport Z ⊆ K →
      ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), z.1 ∉ K →
      tangentialDivergence Z z.1 z.2 = 0 := by
    intro Z hZK z hz
    rw [tangentialDivergence, fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hZK h))]
    simp
  have hμK : V.toMeasure (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ⊤ :=
    V.finite_on_compact K hK hKU
  have hμKtop : V.toMeasure (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) < ⊤ :=
    lt_top_iff_ne_top.mpr hμK
  have hInt : ∀ Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 Z →
      tsupport Z ⊆ K → Integrable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)) ↦ tangentialDivergence Z z.1 z.2) V.toMeasure := by
    intro Z hZ hZK
    have hZc : HasCompactSupport Z := hK.of_isClosed_subset (isClosed_tsupport Z) hZK
    obtain ⟨B, hB⟩ := (hZc.fderiv ℝ).exists_bound_of_continuous (hZ.continuous_fderiv one_ne_zero)
    refine Integrable.mono' ((integrableOn_const (C := d * B) hμK).integrable_indicator
      (s := K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))
      (hK.measurableSet.prod MeasurableSet.univ)) (hmeas Z hZ) (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      exact (hbound Z z).trans (by gcongr; exact hB z.1)
    · rw [indicator_of_notMem hz, hvan Z hZK z (fun h ↦ hz ⟨h, mem_univ _⟩), norm_zero]
  have hIX := hInt X hX hXK
  rw [Metric.tendsto_atTop]
  intro η hη
  set m : ℝ := (V.toMeasure (K ×ˢ (univ : Set (Grassmannian n
    (EuclideanSpace ℝ (Fin N)))))).toReal
  have hm0 : 0 ≤ m := measureReal_nonneg
  obtain ⟨M, hM⟩ := (Metric.tendstoUniformly_iff.mp hconv (η / (2 * (d * m + 1)))
    (by positivity)).exists_forall_of_atTop
  refine ⟨M, fun k hk ↦ ?_⟩
  have hIY := hInt (Y k) (hY k).1 (hY k).2
  rw [firstVariation, firstVariation, Real.dist_eq, ← integral_sub hIY hIX]
  calc |∫ z, tangentialDivergence (Y k) z.1 z.2 - tangentialDivergence X z.1 z.2 ∂V.toMeasure|
      ≤ ∫ z, (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator
          (fun _ ↦ d * (η / (2 * (d * m + 1)))) z ∂V.toMeasure := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          ((integrableOn_const (C := d * (η / (2 * (d * m + 1)))) hμK).integrable_indicator
            (hK.measurableSet.prod MeasurableSet.univ))
          (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
        · rw [indicator_of_mem hz, Real.norm_eq_abs]
          have hsub : tangentialDivergence (Y k) z.1 z.2 - tangentialDivergence X z.1 z.2 =
              LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
                (((fderiv ℝ (Y k) z.1 - fderiv ℝ X z.1).toLinearMap).comp
                  z.2.starProjection.toLinearMap) := by
            simp [tangentialDivergence, LinearMap.sub_comp, ContinuousLinearMap.toLinearMap_sub]
          rw [hsub]
          refine (htrace _ _ (Submodule.starProjection_norm_le _)).trans ?_
          gcongr
          rw [← dist_eq_norm, dist_comm]
          exact (hM k hk z.1).le
        · rw [indicator_of_notMem hz, hvan _ (hY k).2 z (fun h ↦ hz ⟨h, mem_univ _⟩),
            hvan X hXK z (fun h ↦ hz ⟨h, mem_univ _⟩), sub_zero, norm_zero]
    _ = d * (η / (2 * (d * m + 1))) * m := by
        rw [integral_indicator (hK.measurableSet.prod MeasurableSet.univ), setIntegral_const,
          smul_eq_mul, mul_comm]
        rfl
    _ < η := by
        have h1 : 0 < d * m + 1 := by positivity
        have he : d * (η / (2 * (d * m + 1))) * m = η * (d * m) / (2 * (d * m + 1)) := by ring
        rw [he, div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hd0 hm0]


theorem exists_deformation_add_smul (Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hZ : ContDiff ℝ (∞ : ℕ∞ω) Z) (hZc : HasCompactSupport Z) (hZU : tsupport Z ⊆ U)
    (hU : IsOpen U) :
    ∃ s : ℝ, 0 < s ∧
      ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 + (s * p.1) • Z p.2)
        (Ioo (-1) 1 ×ˢ univ) ∧
      (∀ x, (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 + (s * p.1) • Z p.2) (0, x) = x) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, MapsTo (fun x ↦ x + (s * t) • Z x) U U) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x ↦ x + (s * t) • Z x) U) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ tsupport Z → x + (s * t) • Z x = x) ∧
      (∀ x ∈ U, deriv (fun t : ℝ ↦ x + (s * t) • Z x) 0 = s • Z x) := by
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le (by simp)
  obtain ⟨B, hB⟩ := hZc.exists_bound_of_continuous hZ1.continuous
  obtain ⟨C, hC⟩ := (hZc.fderiv ℝ).exists_bound_of_continuous (hZ1.continuous_fderiv one_ne_zero)
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖fderiv ℝ Z x‖ ≤ L :=
    ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  have hLip : ∀ x y, ‖Z x - Z y‖ ≤ L * ‖x - y‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hZ1.differentiable one_ne_zero z)
      (fun z _ ↦ hL z) (mem_univ y) (mem_univ x)
  obtain ⟨δ, hδ, hδU⟩ := hZc.exists_cthickening_subset_open hU hZU
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set s : ℝ := min (1 / (L + 1)) (δ / (B + 1))
  have hs : 0 < s := by
    refine lt_min (by positivity) (by positivity)
  have hsL : s * L < 1 := by
    have h1 : s ≤ 1 / (L + 1) := min_le_left _ _
    calc s * L ≤ 1 / (L + 1) * L := by gcongr
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  have hsB : s * B < δ := by
    have h1 : s ≤ δ / (B + 1) := min_le_right _ _
    calc s * B ≤ δ / (B + 1) * B := by gcongr
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  refine ⟨s, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont : ContDiff ℝ (∞ : ℕ∞ω)
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 + (s * p.1) • Z p.2) :=
      contDiff_snd.add ((contDiff_const.mul contDiff_fst).smul (hZ.comp contDiff_snd))
    exact hcont.contDiffOn.of_le (by simp)
  · intro x
    simp
  · intro t ht x hx
    by_cases hxZ : x ∈ tsupport Z
    · have ht1 : |t| ≤ 1 := (abs_lt.mpr ⟨ht.1, ht.2⟩).le
      have hc : ‖(s * t) • Z x‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |s * t| * ‖Z x‖ = s * |t| * ‖Z x‖ := by rw [abs_mul, abs_of_pos hs]
          _ ≤ s * 1 * B := by gcongr; exact hB x
          _ = s * B := by ring
          _ ≤ δ := hsB.le
      exact hδU (mem_cthickening_of_dist_le (x + (s * t) • Z x) x δ (tsupport Z) hxZ
        (by rw [dist_eq_norm, add_sub_cancel_left]; exact hc))
    · have hzero : Z x = 0 := image_eq_zero_of_notMem_tsupport hxZ
      simpa only [hzero, smul_zero, add_zero] using hx
  · intro t ht x hx y hy hxy
    have hsub : x - y = -((s * t) • (Z x - Z y)) := by
      have hxy' : x + (s * t) • Z x = y + (s * t) • Z y := hxy
      have h1 : x - y = (s * t) • Z y - (s * t) • Z x := by
        calc x - y = (x + (s * t) • Z x) - (y + (s * t) • Z x) := by abel
          _ = (y + (s * t) • Z y) - (y + (s * t) • Z x) := by rw [hxy']
          _ = (s * t) • Z y - (s * t) • Z x := by abel
      rw [h1, smul_sub, neg_sub]
    have hle : ‖x - y‖ ≤ |s * t| * L * ‖x - y‖ := by
      calc ‖x - y‖ = ‖(s * t) • (Z x - Z y)‖ := by rw [hsub, norm_neg]
        _ = |s * t| * ‖Z x - Z y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |s * t| * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hLip x y) (abs_nonneg _)
        _ = |s * t| * L * ‖x - y‖ := by ring
    have hlt : |s * t| * L < 1 := by
      rcases eq_or_lt_of_le hL0 with hL0' | hLpos
      · rw [← hL0', mul_zero]; norm_num
      · have ht1 : |t| < 1 := abs_lt.mpr ⟨ht.1, ht.2⟩
        calc |s * t| * L = s * |t| * L := by rw [abs_mul, abs_of_pos hs]
          _ < s * 1 * L := by gcongr
          _ = s * L := by ring
          _ < 1 := hsL
    by_contra hne
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hc1 : 1 ≤ |s * t| * L := by
      have h1 : |s * t| * L = (|s * t| * L * ‖x - y‖) / ‖x - y‖ :=
        (mul_div_cancel_right₀ _ hpos.ne').symm
      rw [h1]
      exact (le_div_iff₀ hpos).mpr (by simpa using hle)
    linarith
  · intro t ht x hx
    have hzero : Z x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [hzero, smul_zero, add_zero]
  · intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ x + (s * t) • Z x) (s • Z x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ s * t) s 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
      have h2 : HasDerivAt (fun t : ℝ ↦ (s * t) • Z x) (s • Z x) 0 := by
        simpa only [one_smul] using h1.smul_const (Z x)
      exact h2.const_add x
    exact hd.deriv


theorem hasDerivAt_mass_pushforward_eq_zero_of_isStationary (V : Varifold n U)
    (hV : V.isStationary) (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (K : Set (EuclideanSpace ℝ (Fin N))) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ 2 F (Ioo (-1) 1 ×ˢ univ))
    (hzero : ∀ x, F (0, x) = x)
    (hmap : ∀ t ∈ Ioo (-1 : ℝ) 1, MapsTo (fun x ↦ F (t, x)) U U)
    (hinj : ∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x ↦ F (t, x)) U)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ K → F (t, x) = x) :
    HasDerivAt (fun t : ℝ ↦ (V.pushforwardMeasure (fun x ↦ F (t, x))
      (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal) 0 0 := by
  have hFU : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U) :=
    hF.mono (prod_mono Subset.rfl (subset_univ U))
  have hzeroU : ∀ x ∈ U, F (0, x) = x := fun x _ ↦ hzero x
  have hfixU : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, x ∉ K → F (t, x) = x :=
    fun t ht x _ hxK ↦ hfix t ht x hxK
  have hderiv := V.hasDerivAt_mass_pushforward_of_deformation F hFU hzeroU K hK hKU
    hmap hinj hfixU
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
      ((0 : ℝ), x) ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
    fun x ↦ ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  have hsupp : tsupport (initialVelocity F) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    have hconst : (fun t : ℝ ↦ F (t, x)) =ᶠ[𝓝 0] fun _ ↦ x := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with t ht
      exact hfix t ht x hxK
    have hdiff : DifferentiableAt ℝ F (0, x) :=
      (hF.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hpt x))).differentiableAt
        (by norm_num)
    have h0 : initialVelocity F x = 0 := by
      rw [initialVelocity_eq_deriv F x hdiff, hconst.deriv_eq]
      simp
    exact hx h0
  have hcont : ContDiff ℝ 1 (initialVelocity F) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact contDiffAt_initialVelocity F x
      (hF.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hpt x)))
  have htest := (V.isStationary_iff).1 hV (initialVelocity F) hcont
    (hK.of_isClosed_subset (isClosed_tsupport _) hsupp) (hsupp.trans hKU)
  have h0 : V.firstVariation (initialVelocity F) = 0 := htest
  rw [h0] at hderiv
  exact hderiv

theorem isStationary_of_forall_hasDerivAt_mass_pushforward (V : Varifold n U)
    (h : ∀ (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
      ContDiffOn ℝ 2 F (Ioo (-1) 1 ×ˢ univ) → (∀ x, F (0, x) = x) →
      (∀ t ∈ Ioo (-1 : ℝ) 1, MapsTo (fun x ↦ F (t, x)) U U) →
      (∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x ↦ F (t, x)) U) →
      (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ K → F (t, x) = x) →
      HasDerivAt (fun t : ℝ ↦ (V.pushforwardMeasure (fun x ↦ F (t, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal) 0 0) :
    V.isStationary := by
  rw [V.isStationary_iff]
  intro X hX hXc hXU
  have hsmooth : ∀ Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ (∞ : ℕ∞ω) Z → HasCompactSupport Z → tsupport Z ⊆ U →
      V.firstVariation Z = 0 := by
    intro Z hZ hZc hZU
    obtain ⟨s, hs, hcont, hzero, hmap, hinj, hfix, hvel⟩ :=
      exists_deformation_add_smul Z hZ hZc hZU V.isOpen_domain
    have hderiv := V.hasDerivAt_mass_pushforward_of_velocity
      (F := fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 + (s * p.1) • Z p.2) (X := s • Z)
      (hcont.mono (prod_mono Subset.rfl (subset_univ U))) (fun x _ ↦ hzero x)
      (tsupport Z) hZc.isCompact hZU hmap hinj
      (fun t ht x _ hxK ↦ hfix t ht x hxK) hvel
    have h0 : HasDerivAt (fun t : ℝ ↦ (V.pushforwardMeasure
        (fun x ↦ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 + (s * p.1) • Z p.2) (t, x))
        (tsupport Z ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal) 0 0 :=
      h (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 + (s * p.1) • Z p.2) (tsupport Z)
        hZc.isCompact hZU hcont hzero hmap hinj hfix
    have heq : V.firstVariation (s • Z) = 0 := hderiv.unique h0
    rw [V.firstVariation_const_smul s (hZ.of_le (by simp)) hZc] at heq
    exact (mul_eq_zero.mp heq).resolve_left hs.ne'
  obtain ⟨K, Y, hK, hKU, hXK, hY, hconv⟩ :=
    exists_contDiff_approx_test_field_fderiv (U := U) X V.isOpen_domain hX hXc hXU
  have hzero' : ∀ k, V.firstVariation (Y k) = 0 := fun k ↦
    hsmooth (Y k) (hY k).1 (hY k).2.1 ((hY k).2.2.trans hKU)
  have htend := tendsto_integral_tangentialDivergence_of_tendstoUniformly_fderiv V K X Y
    hK hKU hX hXK (fun k ↦ ⟨(hY k).1.of_le (by simp), (hY k).2.2⟩) hconv
  have hconst : Tendsto (fun k ↦ V.firstVariation (Y k)) atTop (𝓝 0) := by
    simp only [hzero']
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hconst

theorem isStationary_iff_forall_hasDerivAt_mass_pushforward (V : Varifold n U) :
    V.isStationary ↔
      ∀ (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
        ContDiffOn ℝ 2 F (Ioo (-1) 1 ×ˢ univ) → (∀ x, F (0, x) = x) →
        (∀ t ∈ Ioo (-1 : ℝ) 1, MapsTo (fun x ↦ F (t, x)) U U) →
        (∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x ↦ F (t, x)) U) →
        (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ K → F (t, x) = x) →
        HasDerivAt (fun t : ℝ ↦ (V.pushforwardMeasure (fun x ↦ F (t, x))
          (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal) 0 0 :=
  ⟨fun hV F K hK hKU hF hzero hmap hinj hfix ↦
      V.hasDerivAt_mass_pushforward_eq_zero_of_isStationary hV F K hK hKU hF hzero hmap hinj hfix,
    fun h ↦ V.isStationary_of_forall_hasDerivAt_mass_pushforward h⟩

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure


