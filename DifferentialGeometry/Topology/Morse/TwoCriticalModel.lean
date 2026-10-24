import DifferentialGeometry.Topology.Morse.SeparableHessian
import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerDefs

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology.Morse

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.IndexOnePartner

noncomputable section

variable {n : ℕ}

private theorem exists_canonical_birth_profile :
    ∃ (g : ℝ → ℝ) (t₁ t₂ : ℝ), ContDiff ℝ ∞ g ∧ -1 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
      (∀ x, x ∉ Ioo (-1 : ℝ) 1 → g x = x) ∧ (∀ x, deriv g x = 0 ↔ x = t₁ ∨ x = t₂) ∧
      deriv (deriv g) t₁ < 0 ∧ 0 < deriv (deriv g) t₂ ∧ g t₂ < g t₁ := by
  set φ : ℝ → ℝ := fun x => expNegInvGlue (1 - (2 * x + 1) ^ 2) with hφdef
  have hφc : ContDiff ℝ ∞ φ := expNegInvGlue.contDiff.comp (by fun_prop)
  have hφcont : Continuous φ := hφc.continuous
  have hφ0 : ∀ x, (x ≤ -1 ∨ 0 ≤ x) → φ x = 0 := by
    intro x hx
    apply expNegInvGlue.zero_of_nonpos
    rcases hx with hx | hx <;> nlinarith only [hx]
  have hφnn : ∀ x, 0 ≤ φ x := fun x => expNegInvGlue.nonneg _
  have hφpos : ∀ x, -1 < x → x < 0 → φ x = Real.exp (-(1 - (2 * x + 1) ^ 2)⁻¹) := by
    intro x h1 h2
    have hq : 0 < 1 - (2 * x + 1) ^ 2 := by nlinarith only [h1, h2]
    change expNegInvGlue _ = _
    simp only [expNegInvGlue, not_le.mpr hq, ite_false]
  set Φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, φ t with hΦdef
  have hΦd : ∀ x, HasDerivAt Φ (φ x) x := fun x =>
    (hφcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hΦzero : ∀ a b, (∀ t ∈ Set.uIcc a b, φ t = 0) → ∫ t in a..b, φ t = 0 := by
    intro a b h
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h]
    simp
  have hΦpos : ∀ x, 0 ≤ x → Φ x = 0 := by
    intro x hx
    exact hΦzero 0 x (fun t ht => hφ0 t (Or.inr (by rw [Set.uIcc_of_le hx] at ht; exact ht.1)))
  have hΦneg : ∀ x, x ≤ -1 → Φ x = Φ (-1) := by
    intro x hx
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (-1))
      (hφcont.intervalIntegrable (μ := MeasureTheory.volume) (-1) x)
    have h2 : ∫ t in (-1 : ℝ)..x, φ t = 0 :=
      hΦzero _ _ (fun t ht => hφ0 t (Or.inl (by rw [Set.uIcc_of_ge hx] at ht; exact ht.2)))
    simp only [hΦdef]
    rw [← h1, h2, add_zero]
  set k : ℝ := Real.exp (4 / 3) with hk
  have hkpos : 0 < k := Real.exp_pos _
  set g : ℝ → ℝ := fun x => x + k * (Φ (x - 1) - Φ x) with hgdef
  have hgd : ∀ x, HasDerivAt g (1 + k * (φ (x - 1) - φ x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => Φ (x - 1)) (φ (x - 1)) x :=
      HasDerivAt.comp_sub_const x 1 (hΦd (x - 1))
    exact (hasDerivAt_id x).add ((h1.sub (hΦd x)).const_mul k)
  have hderiv : deriv g = fun x => 1 + k * (φ (x - 1) - φ x) :=
    funext fun x => (hgd x).deriv
  have hgc : ContDiff ℝ ∞ g := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hgd x).differentiableAt, ?_⟩
    rw [hderiv]
    have h1 : ContDiff ℝ ∞ (fun x : ℝ => φ (x - 1)) := hφc.comp (by fun_prop)
    exact contDiff_const.add (contDiff_const.mul (h1.sub hφc))
  have hloc : ∀ x, -1 < x → x < 0 →
      deriv g x = 1 - Real.exp (4 / 3 - (1 - (2 * x + 1) ^ 2)⁻¹) := by
    intro x h1 h2
    rw [hderiv]
    simp only
    rw [hφ0 (x - 1) (Or.inl (by linarith)), hφpos x h1 h2, hk, sub_eq_add_neg (4 / 3 : ℝ),
      Real.exp_add]
    ring
  have hiff : ∀ x, deriv g x = 0 ↔ x = -3 / 4 ∨ x = -1 / 4 := by
    intro x
    by_cases hx : -1 < x ∧ x < 0
    · rw [hloc x hx.1 hx.2]
      constructor
      · intro h
        have h1 : Real.exp (4 / 3 - (1 - (2 * x + 1) ^ 2)⁻¹) = 1 := by linarith only [h]
        rw [Real.exp_eq_one_iff] at h1
        have h2 : (1 - (2 * x + 1) ^ 2)⁻¹ = 4 / 3 := by linarith only [h1]
        have h3 : 1 - (2 * x + 1) ^ 2 = 3 / 4 := by
          rw [inv_eq_iff_eq_inv] at h2
          rw [h2]
          norm_num
        have h4 : (x + 3 / 4) * (x + 1 / 4) = 0 := by nlinarith only [h3]
        rcases mul_eq_zero.mp h4 with h | h
        · left; linarith only [h]
        · right; linarith only [h]
      · rintro (rfl | rfl) <;> norm_num
    · have h0 : φ x = 0 := by
        apply hφ0 x
        rcases le_or_gt x (-1) with hc | hc
        · exact Or.inl hc
        · rcases le_or_gt 0 x with hd | hd
          · exact Or.inr hd
          · exact absurd ⟨hc, hd⟩ hx
      rw [hderiv]
      simp only [h0, sub_zero]
      constructor
      · intro h
        nlinarith only [h, hφnn (x - 1), hkpos]
      · rintro (rfl | rfl) <;> norm_num at hx
  set h : ℝ → ℝ := fun x => 1 - Real.exp (4 / 3 - (1 - (2 * x + 1) ^ 2)⁻¹) with hhdef
  have hdd : ∀ t, -1 < t → t < 0 → deriv (deriv g) t = deriv h t := by
    intro t h1 h2
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) (fun x hx => hloc x hx.1 hx.2)
  have hhd : ∀ t, 1 - (2 * t + 1) ^ 2 ≠ 0 →
      HasDerivAt h (-(Real.exp (4 / 3 - (1 - (2 * t + 1) ^ 2)⁻¹) *
        (-(-(-(2 * (2 * t + 1) * 2)) / (1 - (2 * t + 1) ^ 2) ^ 2)))) t := by
    intro t ht
    have hq : HasDerivAt (fun x : ℝ => 1 - (2 * x + 1) ^ 2) (-(2 * (2 * t + 1) * 2)) t := by
      have := ((((hasDerivAt_id t).const_mul 2).add_const 1).pow 2).const_sub 1
      exact this.congr_deriv (by simp only [id]; ring)
    exact ((hq.inv ht).const_sub (4 / 3)).exp.const_sub 1
  refine ⟨g, -3 / 4, -1 / 4, hgc, by norm_num, by norm_num, by norm_num, ?_, hiff, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    simp only [hgdef]
    rcases hx with hx | hx
    · rw [hΦneg x hx, hΦneg (x - 1) (by linarith only [hx])]
      ring
    · rw [hΦpos x (by linarith only [hx]), hΦpos (x - 1) (by linarith only [hx])]
      ring
  · rw [hdd _ (by norm_num) (by norm_num), (hhd _ (by norm_num)).deriv]
    norm_num
  · rw [hdd _ (by norm_num) (by norm_num), (hhd _ (by norm_num)).deriv]
    norm_num
  · have hanti : StrictAntiOn g (Set.Icc (-3 / 4 : ℝ) (-1 / 4)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hgc.continuous.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [hloc x (by linarith only [hx.1]) (by linarith only [hx.2])]
      have hq : 3 / 4 < 1 - (2 * x + 1) ^ 2 := by nlinarith only [hx.1, hx.2]
      have hq' : (1 - (2 * x + 1) ^ 2)⁻¹ < 4 / 3 := by
        rw [inv_lt_comm₀ (by linarith) (by norm_num)]
        norm_num
        linarith
      have : 1 < Real.exp (4 / 3 - (1 - (2 * x + 1) ^ 2)⁻¹) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    exact hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

private theorem exists_birth_profile {α' β' S : ℝ} (hαβ : α' < β') (hS : 0 < S) :
    ∃ (g : ℝ → ℝ) (t₁ t₂ : ℝ), ContDiff ℝ ∞ g ∧ α' < t₁ ∧ t₁ < t₂ ∧ t₂ < β' ∧
      (∀ x, x ∉ Ioo α' β' → g x = x) ∧ (∀ x, |g x - x| < S) ∧
      (∀ x, deriv g x = 0 ↔ x = t₁ ∨ x = t₂) ∧
      deriv (deriv g) t₁ < 0 ∧ 0 < deriv (deriv g) t₂ ∧ g t₂ < g t₁ := by
  obtain ⟨g₀, t₁, t₂, hg₀, h1, h12, h2, hid, hcrit, hmax, hmin, hval⟩ :=
    exists_canonical_birth_profile
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u => g₀ u - u) ((hg₀.continuous.sub continuous_id).continuousOn)
  have hbd : ∀ u, |g₀ u - u| ≤ C := by
    intro u
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · have := hC u hu
      simpa [Real.norm_eq_abs] using this
    · have hu' : u ∉ Ioo (-1 : ℝ) 1 := fun h => hu (Ioo_subset_Icc_self h)
      have h0 : |g₀ u - u| = 0 := by rw [hid u hu']; simp
      have := hC (-1) (by simp)
      rw [h0]
      exact le_trans (norm_nonneg _) this
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hbd 0)
  set h : ℝ := (β' - α') / 2 with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  set m : ℝ := (α' + β') / 2 with hm
  set lam : ℝ := min h (S / (C + 1)) with hlam
  have hlam0 : 0 < lam := lt_min hh0 (div_pos hS (by linarith))
  have hlamh : lam ≤ h := min_le_left _ _
  have hlamS : lam ≤ S / (C + 1) := min_le_right _ _
  have hlamne : lam ≠ 0 := hlam0.ne'
  set g : ℝ → ℝ := fun x => m + lam * g₀ ((x - m) / lam) with hgdef
  have hd₀ : Differentiable ℝ g₀ := hg₀.differentiable (by simp)
  have hg₀' : ContDiff ℝ ∞ (deriv g₀) := by
    simpa using hg₀.iterate_deriv 1
  have hd₁ : Differentiable ℝ (deriv g₀) := hg₀'.differentiable (by simp)
  have hinner : ∀ x, HasDerivAt (fun x : ℝ => (x - m) / lam) (1 / lam) x := by
    intro x
    simpa using ((hasDerivAt_id x).sub_const m).div_const lam
  have hderiv : deriv g = fun x => deriv g₀ ((x - m) / lam) := by
    funext x
    have h1 : HasDerivAt (g₀ ∘ fun x : ℝ => (x - m) / lam)
        (deriv g₀ ((x - m) / lam) * (1 / lam)) x :=
      (hd₀ _).hasDerivAt.comp x (hinner x)
    have h2 := (h1.const_mul lam).const_add m
    have e : lam * (deriv g₀ ((x - m) / lam) * (1 / lam)) = deriv g₀ ((x - m) / lam) := by
      field_simp
    rw [e] at h2
    exact h2.deriv
  have hderiv2 : deriv (deriv g) = fun x => deriv (deriv g₀) ((x - m) / lam) / lam := by
    rw [hderiv]
    funext x
    have h1 : HasDerivAt (deriv g₀ ∘ fun x : ℝ => (x - m) / lam)
        (deriv (deriv g₀) ((x - m) / lam) * (1 / lam)) x :=
      (hd₁ _).hasDerivAt.comp x (hinner x)
    have e : deriv (deriv g₀) ((x - m) / lam) * (1 / lam) =
        deriv (deriv g₀) ((x - m) / lam) / lam := by
      ring
    rw [e] at h1
    exact h1.deriv
  have hback : ∀ t, ((m + lam * t) - m) / lam = t := by
    intro t
    field_simp
    ring
  refine ⟨g, m + lam * t₁, m + lam * t₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ContDiff ℝ ∞ (fun x : ℝ => (x - m) / lam) :=
      (contDiff_id.sub contDiff_const).div_const lam
    exact contDiff_const.add (contDiff_const.mul (hg₀.comp this))
  · have : -lam < lam * t₁ := by nlinarith only [h1, hlam0]
    rw [hm]; rw [hh] at hlamh; linarith
  · nlinarith only [h12, hlam0]
  · have : lam * t₂ < lam := by nlinarith only [h2, hlam0]
    rw [hm]; rw [hh] at hlamh; linarith
  · intro x hx
    have hu : (x - m) / lam ∉ Ioo (-1 : ℝ) 1 := by
      rintro ⟨hl, hr⟩
      apply hx
      rw [lt_div_iff₀ hlam0] at hl
      rw [div_lt_iff₀ hlam0] at hr
      rw [hm] at hl hr; rw [hh] at hlamh
      constructor <;> linarith
    change m + lam * g₀ ((x - m) / lam) = x
    rw [hid _ hu]
    field_simp
    ring
  · intro x
    have e : g x - x = lam * (g₀ ((x - m) / lam) - (x - m) / lam) := by
      change m + lam * g₀ ((x - m) / lam) - x = _
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hlam0]
    have hb := hbd ((x - m) / lam)
    calc lam * |g₀ ((x - m) / lam) - (x - m) / lam| ≤ lam * C :=
          mul_le_mul_of_nonneg_left hb hlam0.le
      _ ≤ S / (C + 1) * C := mul_le_mul_of_nonneg_right hlamS hC0
      _ < S := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith only [hS, hC0]
  · intro x
    rw [hderiv]
    simp only
    rw [hcrit]
    constructor
    · rintro (hx | hx)
      · left
        rw [← hx]; field_simp; ring
      · right
        rw [← hx]; field_simp; ring
    · rintro (hx | hx)
      · left; rw [hx, hback]
      · right; rw [hx, hback]
  · rw [hderiv2]
    simp only
    rw [hback]
    exact div_neg_of_neg_of_pos hmax hlam0
  · rw [hderiv2]
    simp only
    rw [hback]
    exact div_pos hmin hlam0
  · change m + lam * g₀ ((m + lam * t₂ - m) / lam) < m + lam * g₀ ((m + lam * t₁ - m) / lam)
    rw [hback, hback]
    nlinarith only [hval, hlam0]

theorem hessian_diagModel {F : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ} (i₀ : Fin n) (w : Fin n → ℝ)
    (t : ℝ) (hg : ContDiff ℝ ∞ g) (hgt : deriv g t = 0) (hg2 : deriv (deriv g) t ≠ 0)
    (hw : ∀ j, j ≠ i₀ → w j ≠ 0)
    (hF : F =ᶠ[𝓝 (t • Pi.single i₀ (1 : ℝ))]
      fun y => g (y i₀) + ∑ j, (if j = i₀ then 0 else w j * y j ^ 2)) :
    fderiv ℝ F (t • Pi.single i₀ (1 : ℝ)) = 0 ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t • Pi.single i₀ (1 : ℝ))) =
        {j | j ≠ i₀ ∧ w j < 0}.ncard + (if deriv (deriv g) t < 0 then 1 else 0) := by
  exact DifferentialGeometry.Topology.Morse.hessian_add_sum_sq i₀ w t hg hgt hg2 hw hF

private theorem fderiv_taperedModel_eq_zero_iff (i₀ : Fin n) {κ : ℝ} (hκ : 0 < κ) {w : Fin n → ℝ}
    (hw : ∀ j, j ≠ i₀ → |w j| = κ) {s a b γ : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hγ : ContDiff ℝ ∞ γ) {t₁ t₂ : ℝ}
    (hs' : ∀ x, deriv s x = -1 ↔ x = t₁ ∨ x = t₂) (ha0 : a 0 = 1)
    (hsa : ∀ x t, |s x * deriv a t| < κ)
    (hba : ∃ U : Set ℝ, IsOpen U ∧ tsupport a ⊆ U ∧ EqOn b 1 U)
    (hγs : ∃ U : Set ℝ, IsOpen U ∧ tsupport s ⊆ U ∧ EqOn γ 1 U)
    (hγb : ∀ x t, 0 ≤ t → |deriv γ x| * (κ * t * |b t|) < 1) :
    ∀ y, fderiv ℝ (taperedModel i₀ w s a b γ) y = 0 ↔
      y = t₁ • Pi.single i₀ (1 : ℝ) ∨ y = t₂ • Pi.single i₀ (1 : ℝ) := by
  intro y
  classical
  have _ : 0 ≤ κ := hκ.le
  have hsq : ∀ (c : Fin n → ℝ) (z : Fin n → ℝ),
      HasFDerivAt (fun y : Fin n → ℝ => ∑ j, c j * y j ^ 2)
        (∑ j, (c j * (2 * z j)) • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) z := by
    intro c z
    apply HasFDerivAt.fun_sum
    intro j _
    have h1 := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) j z).pow 2).const_mul (c j)
    convert h1 using 1
    ext v
    simp
    ring
  have hR : offAxisSq i₀ = fun y : Fin n → ℝ => ∑ j, (if j = i₀ then 0 else 1) * y j ^ 2 := by
    funext y
    simp only [offAxisSq]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hQ : diagQuad i₀ w = fun y : Fin n → ℝ => ∑ j, (if j = i₀ then 0 else w j) * y j ^ 2 := by
    funext y
    simp only [diagQuad]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hx : ∀ z : Fin n → ℝ, HasFDerivAt (fun y : Fin n → ℝ => y i₀)
      (ContinuousLinearMap.proj i₀ : (Fin n → ℝ) →L[ℝ] ℝ) z := fun z =>
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i₀ z
  have hdiff : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ t, HasDerivAt g (deriv g t) t := fun hg t =>
    ((hg.differentiable (by simp)) t).hasDerivAt
  have hDv : ∀ z v : Fin n → ℝ, fderiv ℝ (taperedModel i₀ w s a b γ) z v =
      v i₀ + (s (z i₀) * (deriv a (offAxisSq i₀ z) *
          ∑ j, (if j = i₀ then 0 else 1) * (2 * z j) * v j) +
        a (offAxisSq i₀ z) * (deriv s (z i₀) * v i₀)) +
      (γ (z i₀) * diagQuad i₀ w z * (deriv b (offAxisSq i₀ z) *
          ∑ j, (if j = i₀ then 0 else 1) * (2 * z j) * v j) +
        b (offAxisSq i₀ z) * (γ (z i₀) * ∑ j, (if j = i₀ then 0 else w j) * (2 * z j) * v j +
          diagQuad i₀ w z * (deriv γ (z i₀) * v i₀))) := by
    intro z v
    have hr := hsq (fun j => if j = i₀ then 0 else 1) z
    have hq := hsq (fun j => if j = i₀ then 0 else w j) z
    rw [← hR] at hr
    rw [← hQ] at hq
    have hsx := (hdiff hs (z i₀)).comp_hasFDerivAt z (hx z)
    have hγx := (hdiff hγ (z i₀)).comp_hasFDerivAt z (hx z)
    have har := (hdiff ha (offAxisSq i₀ z)).comp_hasFDerivAt z hr
    have hbr := (hdiff hb (offAxisSq i₀ z)).comp_hasFDerivAt z hr
    have hF := ((hx z).add (hsx.mul har)).add ((hγx.mul hq).mul hbr)
    have hF' : HasFDerivAt (taperedModel i₀ w s a b γ) _ z := hF
    rw [hF'.fderiv]
    simp only [add_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  have hsum0 : ∀ (c z : Fin n → ℝ),
      ∑ j, (if j = i₀ then 0 else c j) * (2 * z j) * (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j = 0 := by
    intro c z
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i₀ <;> simp [hj]
  have hsumk : ∀ (c z : Fin n → ℝ) (k : Fin n), k ≠ i₀ →
      ∑ j, (if j = i₀ then 0 else c j) * (2 * z j) * (Pi.single k (1 : ℝ) : Fin n → ℝ) j = c k * (2 * z k) := by
    intro c z k hk
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk
      simp [hjk]
    · simp
  have hsumax : ∀ (c v : Fin n → ℝ) (t : ℝ),
      ∑ j, (if j = i₀ then 0 else c j) * (2 * (t • (Pi.single i₀ (1 : ℝ) : Fin n → ℝ)) j) * v j = 0 := by
    intro c v t
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i₀ <;> simp [hj]
  have hax : ∀ t : ℝ, offAxisSq i₀ (t • Pi.single i₀ (1 : ℝ)) = 0 ∧
      diagQuad i₀ w (t • Pi.single i₀ (1 : ℝ)) = 0 := by
    intro t
    constructor
    · simp only [offAxisSq]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i₀ <;> simp [hj]
    · simp only [diagQuad]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i₀ <;> simp [hj]
  constructor
  · intro h0
    have hD : ∀ v, fderiv ℝ (taperedModel i₀ w s a b γ) y v = 0 := fun v => by
      rw [h0]; rfl
    have h1 := hD (Pi.single i₀ 1)
    rw [hDv] at h1
    simp only [hsum0, Pi.single_eq_same, mul_zero, mul_one] at h1
    have hRnn : 0 ≤ offAxisSq i₀ y := by
      simp only [offAxisSq]
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact le_rfl
      · positivity
    have hqle : |diagQuad i₀ w y| ≤ κ * offAxisSq i₀ y := by
      simp only [diagQuad, offAxisSq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hj : j = i₀
      · simp [hj]
      · simp only [hj, ↓reduceIte, abs_mul, hw j hj]
        rw [abs_of_nonneg (sq_nonneg _)]
    by_cases hsa0 : deriv s (y i₀) = 0 ∨ a (offAxisSq i₀ y) = 0
    · exfalso
      have hz : a (offAxisSq i₀ y) * deriv s (y i₀) = 0 := by
        rcases hsa0 with h | h <;> simp [h]
      rw [hz, add_zero] at h1
      have hlt := hγb (y i₀) (offAxisSq i₀ y) hRnn
      have hle : |b (offAxisSq i₀ y) * (diagQuad i₀ w y * deriv γ (y i₀))| ≤
          |deriv γ (y i₀)| * (κ * offAxisSq i₀ y * |b (offAxisSq i₀ y)|) := by
        rw [abs_mul, abs_mul]
        have h3 := abs_nonneg (b (offAxisSq i₀ y))
        have h4 := abs_nonneg (deriv γ (y i₀))
        calc |b (offAxisSq i₀ y)| * (|diagQuad i₀ w y| * |deriv γ (y i₀)|)
            ≤ |b (offAxisSq i₀ y)| * ((κ * offAxisSq i₀ y) * |deriv γ (y i₀)|) := by
              gcongr
          _ = _ := by ring
      have heq : b (offAxisSq i₀ y) * (diagQuad i₀ w y * deriv γ (y i₀)) = -1 := by linarith
      rw [heq] at hle
      norm_num at hle
      linarith
    · rw [not_or] at hsa0
      obtain ⟨hs0, ha0'⟩ := hsa0
      obtain ⟨U, hU, haU, hbU⟩ := hba
      obtain ⟨V, hV, hsV, hγV⟩ := hγs
      have hxV : y i₀ ∈ V := hsV (support_deriv_subset (Function.mem_support.2 hs0))
      have hRU : offAxisSq i₀ y ∈ U := haU (subset_tsupport a (Function.mem_support.2 ha0'))
      have hγ1 : γ (y i₀) = 1 := hγV hxV
      have hb1 : b (offAxisSq i₀ y) = 1 := hbU hRU
      have hb' : deriv b (offAxisSq i₀ y) = 0 := by
        rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hRU) hbU).deriv_eq]
        exact deriv_const _ _
      have hyk : ∀ k, k ≠ i₀ → y k = 0 := by
        intro k hk
        have h2 := hD (Pi.single k 1)
        rw [hDv] at h2
        simp only [hsumk _ _ k hk, Pi.single_eq_of_ne' hk, mul_zero,
          add_zero, zero_add, hγ1, hb1, hb', one_mul, zero_mul] at h2
        have hne : s (y i₀) * deriv a (offAxisSq i₀ y) + w k ≠ 0 := by
          intro h
          have hwk : w k = -(s (y i₀) * deriv a (offAxisSq i₀ y)) := by linarith
          have := hsa (y i₀) (offAxisSq i₀ y)
          rw [← abs_neg, ← hwk, hw k hk] at this
          exact lt_irrefl _ this
        have h3 : (2 * y k) * (s (y i₀) * deriv a (offAxisSq i₀ y) + w k) = 0 := by
          linear_combination h2
        rcases mul_eq_zero.1 h3 with h | h
        · linarith
        · exact absurd h hne
      have hR0 : offAxisSq i₀ y = 0 := by
        simp only [offAxisSq]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = i₀
        · simp [hj]
        · simp [hj, hyk j hj]
      have hq0 : diagQuad i₀ w y = 0 := by
        simp only [diagQuad]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = i₀
        · simp [hj]
        · simp [hj, hyk j hj]
      rw [hR0, hq0, ha0] at h1
      have hsx : deriv s (y i₀) = -1 := by linarith
      have hy : y = y i₀ • Pi.single i₀ (1 : ℝ) := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj, hyk j hj]
      rcases (hs' (y i₀)).1 hsx with h | h
      · left; rw [hy, h]
      · right; rw [hy, h]
  · have hback : ∀ t : ℝ, deriv s t = -1 →
        fderiv ℝ (taperedModel i₀ w s a b γ) (t • Pi.single i₀ (1 : ℝ)) = 0 := by
      intro t ht
      ext1 v
      rw [hDv, hsumax, hsumax, (hax t).1, (hax t).2, ha0]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ht]
      simp
    rintro (rfl | rfl)
    · exact hback t₁ ((hs' t₁).2 (Or.inl rfl))
    · exact hback t₂ ((hs' t₂).2 (Or.inr rfl))

private theorem exists_two_critical_model_fat {l : ℕ} (hl : l < n) (i₀ : Fin n) {α β : ℝ} (hαβ : α < β) :
    ∃ (F : (Fin n → ℝ) → ℝ) (K : Set (Fin n → ℝ)) (t₁ t₂ : ℝ),
      ContDiff ℝ ∞ F ∧ IsCompact K ∧ K ⊆ {y | α < y i₀ ∧ y i₀ < β} ∧
      (∀ y, y ∉ K → F y = y i₀) ∧ (∀ y ∈ K, α < F y ∧ F y < β) ∧ t₁ < t₂ ∧
      t₁ • Pi.single i₀ (1 : ℝ) ∈ K ∧ t₂ • Pi.single i₀ (1 : ℝ) ∈ K ∧
      F (t₂ • Pi.single i₀ (1 : ℝ)) < F (t₁ • Pi.single i₀ (1 : ℝ)) ∧
      (∀ y, fderiv ℝ F y = 0 ↔
        y = t₁ • Pi.single i₀ (1 : ℝ) ∨ y = t₂ • Pi.single i₀ (1 : ℝ)) ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ))) = l + 1 ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ))) = l := by
  classical
  have bdd : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → ∀ p q : ℝ, (∀ x, x ∉ Icc p q → deriv h x = 0) →
      ∃ C, 0 ≤ C ∧ ∀ x, |deriv h x| ≤ C := by
    intro h hh p q hz
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn
      (hh.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc p q
    · have := hC x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [hz x hx, abs_zero]
      exact le_max_right _ _
  have dz : ∀ (h : ℝ → ℝ) (c : ℝ) (U : Set ℝ), IsOpen U → (∀ x ∈ U, h x = c) →
      ∀ x ∈ U, deriv h x = 0 := by
    intro h c U hU hc x hx
    have hev : h =ᶠ[𝓝 x] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds hx) hc
    rw [hev.deriv_eq]
    simp
  set R₀ : ℝ → ℝ := Real.smoothTransition with hR₀def
  have hR₀c : ContDiff ℝ ∞ R₀ := Real.smoothTransition.contDiff
  have hR₀0 : ∀ u, u ≤ 0 → R₀ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos hu
  have hR₀1 : ∀ u, 1 ≤ u → R₀ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le hu
  have hR₀nn : ∀ u, 0 ≤ R₀ u := fun u => Real.smoothTransition.nonneg u
  have hR₀le : ∀ u, R₀ u ≤ 1 := fun u => Real.smoothTransition.le_one u
  set δ := β - α with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set x₀ := α + δ / 6 with hx₀def
  set x₁ := β - δ / 6 with hx₁def
  set ℓ := δ / 12 with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; positivity
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → ℝ, γ = fun x => R₀ ((x - x₀) / ℓ) * R₀ ((x₁ - x) / ℓ) :=
    ⟨_, rfl⟩
  have hγc : ContDiff ℝ ∞ γ := by
    rw [hγdef]
    exact (hR₀c.comp ((contDiff_id.sub contDiff_const).div_const ℓ)).mul
      (hR₀c.comp ((contDiff_const.sub contDiff_id).div_const ℓ))
  have hγ0l : ∀ x, x ≤ x₀ → γ x = 0 := by
    intro x hx
    rw [hγdef]
    simp only
    rw [hR₀0 ((x - x₀) / ℓ) (div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ.le), zero_mul]
  have hγ0r : ∀ x, x₁ ≤ x → γ x = 0 := by
    intro x hx
    rw [hγdef]
    simp only
    rw [hR₀0 ((x₁ - x) / ℓ) (div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ.le), mul_zero]
  have hγ1 : ∀ x, x₀ + ℓ ≤ x → x ≤ x₁ - ℓ → γ x = 1 := by
    intro x h1 h2
    rw [hγdef]
    simp only
    rw [hR₀1 ((x - x₀) / ℓ) ((one_le_div hℓ).2 (by linarith)),
      hR₀1 ((x₁ - x) / ℓ) ((one_le_div hℓ).2 (by linarith)), mul_one]
  have hγnn : ∀ x, 0 ≤ γ x := by
    intro x; rw [hγdef]; exact mul_nonneg (hR₀nn _) (hR₀nn _)
  have hγle : ∀ x, γ x ≤ 1 := by
    intro x; rw [hγdef]
    exact (mul_le_mul (hR₀le _) (hR₀le _) (hR₀nn _) zero_le_one).trans (le_of_eq (one_mul 1))
  obtain ⟨Cγ, hCγ0, hCγ⟩ := bdd γ hγc x₀ x₁ (by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · exact dz γ 0 (Iio x₀) isOpen_Iio (fun z hz => hγ0l z (le_of_lt hz)) x hx
    · exact dz γ 0 (Ioi x₁) isOpen_Ioi (fun z hz => hγ0r z (le_of_lt hz)) x hx)
  set T := min (1 / (4 * (Cγ + 1))) (δ / 24) with hTdef
  have hT : 0 < T := lt_min (by positivity) (by positivity)
  have hT1 : T ≤ 1 / (4 * (Cγ + 1)) := min_le_left _ _
  have hT2 : T ≤ δ / 24 := min_le_right _ _
  have hT1' : T * (4 * (Cγ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hT1
  obtain ⟨a, hadef⟩ : ∃ a : ℝ → ℝ, a = fun t => 1 - R₀ (4 * t / T - 1) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ → ℝ, b = fun t => 1 - R₀ (t / T - 1) := ⟨_, rfl⟩
  have hac : ContDiff ℝ ∞ a := by
    rw [hadef]
    exact contDiff_const.sub (hR₀c.comp ((contDiff_const.mul contDiff_id).div_const T |>.sub
      contDiff_const))
  have hbc : ContDiff ℝ ∞ b := by
    rw [hbdef]
    exact contDiff_const.sub (hR₀c.comp (contDiff_id.div_const T |>.sub contDiff_const))
  have ha1 : ∀ t, t ≤ T / 4 → a t = 1 := by
    intro t ht
    rw [hadef]
    simp only
    have : 4 * t / T ≤ 1 := by rw [div_le_one hT]; linarith
    rw [hR₀0 _ (by linarith), sub_zero]
  have ha0' : ∀ t, T / 2 ≤ t → a t = 0 := by
    intro t ht
    rw [hadef]
    simp only
    have : 2 ≤ 4 * t / T := by rw [le_div_iff₀ hT]; linarith
    rw [hR₀1 _ (by linarith), sub_self]
  have hann : ∀ t, 0 ≤ a t := by intro t; rw [hadef]; simp only; linarith [hR₀le (4 * t / T - 1)]
  have hale : ∀ t, a t ≤ 1 := by intro t; rw [hadef]; simp only; linarith [hR₀nn (4 * t / T - 1)]
  have hb1 : ∀ t, t ≤ T → b t = 1 := by
    intro t ht
    rw [hbdef]
    simp only
    have : t / T ≤ 1 := by rw [div_le_one hT]; linarith
    rw [hR₀0 _ (by linarith), sub_zero]
  have hb0 : ∀ t, 2 * T ≤ t → b t = 0 := by
    intro t ht
    rw [hbdef]
    simp only
    have : 2 ≤ t / T := by rw [le_div_iff₀ hT]; linarith
    rw [hR₀1 _ (by linarith), sub_self]
  have hbnn : ∀ t, 0 ≤ b t := by intro t; rw [hbdef]; simp only; linarith [hR₀le (t / T - 1)]
  have hble : ∀ t, b t ≤ 1 := by intro t; rw [hbdef]; simp only; linarith [hR₀nn (t / T - 1)]
  obtain ⟨Ca, hCa0, hCa⟩ := bdd a hac (T / 4) (T / 2) (by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · exact dz a 1 (Iio (T / 4)) isOpen_Iio (fun z hz => ha1 z (le_of_lt hz)) x hx
    · exact dz a 0 (Ioi (T / 2)) isOpen_Ioi (fun z hz => ha0' z (le_of_lt hz)) x hx)
  set S := min (δ / 24) (1 / (2 * (Ca + 1))) with hSdef
  have hS : 0 < S := lt_min (by positivity) (by positivity)
  have hS1 : S ≤ δ / 24 := min_le_left _ _
  have hS2 : S * (2 * (Ca + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set α' := α + δ / 3 with hα'def
  set β' := β - δ / 3 with hβ'def
  obtain ⟨g, t₁, t₂, hg, ht₁, ht₁₂, ht₂, hgid, hgS, hgcrit, hg₁, hg₂, hgap⟩ :=
    exists_birth_profile (α' := α') (β' := β') (by rw [hα'def, hβ'def]; linarith) hS
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ → ℝ, s = fun x => g x - x := ⟨_, rfl⟩
  have hsc : ContDiff ℝ ∞ s := by rw [hsdef]; exact hg.sub contDiff_id
  have hs0 : ∀ x, x ∉ Ioo α' β' → s x = 0 := by
    intro x hx; rw [hsdef]; simp only; rw [hgid x hx, sub_self]
  have hsS : ∀ x, |s x| < S := by intro x; rw [hsdef]; exact hgS x
  have hsd : ∀ x, deriv s x = deriv g x - 1 := by
    intro x
    rw [hsdef]
    exact ((hg.differentiable (by simp) x).hasDerivAt.sub (hasDerivAt_id' x)).deriv
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ i₀ = ⟨n - 1, by omega⟩ :=
    ⟨Equiv.swap i₀ _, Equiv.swap_apply_left _ _⟩
  obtain ⟨w, hwdef⟩ : ∃ w : Fin n → ℝ,
      w = fun j => if ((σ j : Fin n) : ℕ) < l then -1 else 1 := ⟨_, rfl⟩
  have hwabs : ∀ j, |w j| = 1 := by
    intro j; rw [hwdef]; simp only; split_ifs <;> simp
  have hJ : {j | j ≠ i₀ ∧ w j < 0}.ncard = l := by
    have hset : {j | j ≠ i₀ ∧ w j < 0} =
        σ.symm '' ((({k | (k : ℕ) < l} : Finset (Fin n))) : Set (Fin n)) := by
      rw [Equiv.image_symm_eq_preimage]
      ext j
      simp only [mem_ofPred_eq, mem_preimage, Finset.coe_filter, Finset.mem_univ, true_and, hwdef]
      by_cases h : ((σ j : Fin n) : ℕ) < l
      · rw [ite_eq_left h]
        refine ⟨fun _ => h, fun _ => ⟨?_, by norm_num⟩⟩
        rintro rfl
        rw [hσ] at h
        simp only at h
        omega
      · rw [ite_eq_right h]
        exact ⟨fun h' => absurd h'.2 (by norm_num), fun h' => absurd h' h⟩
    rw [hset, Set.ncard_image_of_injective _ σ.symm.injective, Set.ncard_coe_finset,
      Fin.card_filter_val_lt, min_eq_right hl.le]
  have hsingle : ∀ (t : ℝ) (j : Fin n),
      (t • Pi.single i₀ (1 : ℝ)) j = if j = i₀ then t else 0 := by
    intro t j; by_cases h : j = i₀ <;> simp [h]
  have hoffe : ∀ t : ℝ, offAxisSq i₀ (t • Pi.single i₀ (1 : ℝ)) = 0 := by
    intro t; unfold offAxisSq
    exact Finset.sum_eq_zero (fun j _ => by by_cases h : j = i₀ <;> simp [h, hsingle])
  have hQe : ∀ t : ℝ, diagQuad i₀ w (t • Pi.single i₀ (1 : ℝ)) = 0 := by
    intro t; unfold diagQuad
    exact Finset.sum_eq_zero (fun j _ => by by_cases h : j = i₀ <;> simp [h, hsingle])
  have hoffc : ContDiff ℝ ∞ (offAxisSq i₀ : (Fin n → ℝ) → ℝ) := by
    change ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∑ j, if j = i₀ then (0 : ℝ) else y j ^ 2)
    refine ContDiff.sum fun j _ => ?_
    by_cases h : j = i₀
    · simp only [h, ite_true]; exact contDiff_const
    · simp only [h, ite_false]; exact (contDiff_apply ℝ ℝ j).pow 2
  have hQc : ContDiff ℝ ∞ (diagQuad i₀ w : (Fin n → ℝ) → ℝ) := by
    change ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∑ j, if j = i₀ then (0 : ℝ) else w j * y j ^ 2)
    refine ContDiff.sum fun j _ => ?_
    by_cases h : j = i₀
    · simp only [h, ite_true]; exact contDiff_const
    · simp only [h, ite_false]; exact contDiff_const.mul ((contDiff_apply ℝ ℝ j).pow 2)
  have hoffnn : ∀ y, 0 ≤ offAxisSq i₀ y := by
    intro y; unfold offAxisSq
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hsq : ∀ y (j : Fin n), j ≠ i₀ → y j ^ 2 ≤ offAxisSq i₀ y := by
    intro y j hj; unfold offAxisSq
    have := Finset.single_le_sum (f := fun k => if k = i₀ then (0 : ℝ) else y k ^ 2)
      (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ j)
    simpa [hj] using this
  have hQle : ∀ y, |diagQuad i₀ w y| ≤ offAxisSq i₀ y := by
    intro y; unfold diagQuad offAxisSq
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · simp
    · rw [abs_mul, hwabs, one_mul, abs_of_nonneg (by positivity)]
  obtain ⟨F, hFdef⟩ : ∃ F : (Fin n → ℝ) → ℝ, F = taperedModel i₀ w s a b γ := ⟨_, rfl⟩
  have hFy : ∀ y, F y = y i₀ + s (y i₀) * a (offAxisSq i₀ y) +
      γ (y i₀) * diagQuad i₀ w y * b (offAxisSq i₀ y) := by
    intro y; rw [hFdef]; rfl
  have hFc : ContDiff ℝ ∞ F := by
    have happ : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y i₀) := contDiff_apply ℝ ℝ i₀
    rw [hFdef]
    exact (happ.add ((hsc.comp happ).mul (hac.comp hoffc))).add
      (((hγc.comp happ).mul hQc).mul (hbc.comp hoffc))
  have hFe : ∀ t : ℝ, F (t • Pi.single i₀ (1 : ℝ)) = g t := by
    intro t
    rw [hFy, hoffe, hQe, hsingle, ite_eq_left rfl, hsdef, ha1 0 (by positivity)]
    ring
  have hx₀α' : x₀ + ℓ < α' := by rw [hx₀def, hℓdef, hα'def]; linarith
  have hβ'x₁ : β' < x₁ - ℓ := by rw [hx₁def, hℓdef, hβ'def]; linarith
  have hloc : ∀ t ∈ Ioo α' β', F =ᶠ[𝓝 (t • Pi.single i₀ (1 : ℝ))]
      fun y => g (y i₀) + ∑ j, (if j = i₀ then 0 else w j * y j ^ 2) := by
    intro t ht
    have hopen : IsOpen {y : Fin n → ℝ | y i₀ ∈ Ioo (x₀ + ℓ) (x₁ - ℓ) ∧ offAxisSq i₀ y < T / 4} :=
      (isOpen_Ioo.preimage (continuous_apply i₀)).inter
        (isOpen_lt hoffc.continuous continuous_const)
    have hmem : t • Pi.single i₀ (1 : ℝ) ∈
        {y : Fin n → ℝ | y i₀ ∈ Ioo (x₀ + ℓ) (x₁ - ℓ) ∧ offAxisSq i₀ y < T / 4} := by
      refine ⟨?_, ?_⟩
      · rw [hsingle, ite_eq_left rfl]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [hoffe]; positivity
    filter_upwards [hopen.mem_nhds hmem] with y hy
    rw [hFy, hγ1 _ hy.1.1.le hy.1.2.le, ha1 _ hy.2.le, hb1 _ (by linarith [hy.2]), hsdef]
    unfold diagQuad
    ring
  have hw0 : ∀ j, j ≠ i₀ → w j ≠ 0 := by
    intro j _ h
    have := hwabs j
    rw [h, abs_zero] at this
    norm_num at this
  obtain ⟨-, hsep₁, hsig₁⟩ := hessian_diagModel (F := F) (g := g) i₀ w t₁ hg
    ((hgcrit t₁).2 (Or.inl rfl)) hg₁.ne hw0 (hloc t₁ ⟨ht₁, by linarith⟩)
  obtain ⟨-, hsep₂, hsig₂⟩ := hessian_diagModel (F := F) (g := g) i₀ w t₂ hg
    ((hgcrit t₂).2 (Or.inr rfl)) hg₂.ne' hw0 (hloc t₂ ⟨by linarith, ht₂⟩)
  have hs' : ∀ x, deriv s x = -1 ↔ x = t₁ ∨ x = t₂ := by
    intro x
    rw [hsd, ← hgcrit x]
    constructor <;> intro h <;> linarith
  have hsa : ∀ x t, |s x * deriv a t| < 1 := by
    intro x t
    rw [abs_mul]
    calc |s x| * |deriv a t| ≤ S * Ca := mul_le_mul (hsS x).le (hCa t) (abs_nonneg _) hS.le
      _ < 1 := by nlinarith only [hS2, hS, hCa0]
  have hba : ∃ U : Set ℝ, IsOpen U ∧ tsupport a ⊆ U ∧ EqOn b 1 U := by
    refine ⟨Iio T, isOpen_Iio, ?_, fun t ht => hb1 t (le_of_lt ht)⟩
    have hsub : tsupport a ⊆ Iic (T / 2) := by
      refine closure_minimal (fun t ht => ?_) isClosed_Iic
      by_contra h
      rw [mem_Iic, not_le] at h
      exact ht (ha0' t h.le)
    exact hsub.trans fun t ht => show t < T from lt_of_le_of_lt (mem_Iic.mp ht) (by linarith)
  have hγs : ∃ U : Set ℝ, IsOpen U ∧ tsupport s ⊆ U ∧ EqOn γ 1 U := by
    refine ⟨Ioo (x₀ + ℓ) (x₁ - ℓ), isOpen_Ioo, ?_, fun x hx => hγ1 x hx.1.le hx.2.le⟩
    have hsub : tsupport s ⊆ Icc α' β' := by
      refine closure_minimal (fun x hx => ?_) isClosed_Icc
      by_contra h
      exact hx (hs0 x fun h' => h (Ioo_subset_Icc_self h'))
    exact hsub.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hγb : ∀ x t, 0 ≤ t → |deriv γ x| * (1 * t * |b t|) < 1 := by
    intro x t ht
    have htb : 1 * t * |b t| ≤ 2 * T := by
      rw [abs_of_nonneg (hbnn t), one_mul]
      by_cases h : 2 * T ≤ t
      · rw [hb0 t h, mul_zero]; positivity
      · rw [not_le] at h
        calc t * b t ≤ t * 1 := mul_le_mul_of_nonneg_left (hble t) ht
          _ = t := mul_one t
          _ ≤ 2 * T := h.le
    calc |deriv γ x| * (1 * t * |b t|) ≤ Cγ * (2 * T) :=
          mul_le_mul (hCγ x) htb (by positivity) hCγ0
      _ < 1 := by nlinarith only [hT1', hCγ0, hT]
  have hcrit := fderiv_taperedModel_eq_zero_iff i₀ one_pos (w := w) (fun j _ => hwabs j) hsc hac
    hbc hγc hs' (ha1 0 (by positivity)) hsa hba hγs hγb
  rw [← hFdef] at hcrit
  obtain ⟨K, hKdef⟩ : ∃ K : Set (Fin n → ℝ),
      K = {y | y i₀ ∈ Icc x₀ x₁ ∧ offAxisSq i₀ y ≤ 2 * T} := ⟨_, rfl⟩
  have hKclosed : IsClosed K := by
    rw [hKdef]
    exact (isClosed_Icc.preimage (continuous_apply i₀)).inter
      (isClosed_le hoffc.continuous continuous_const)
  have hKc : IsCompact K := by
    set Rb := |x₀| + |x₁| + 2 * T + 1 with hRb
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ => isCompact_Icc (a := -Rb) (b := Rb))) hKclosed ?_
    intro y hy
    rw [hKdef] at hy
    rw [mem_univ_pi]
    intro j
    rw [mem_Icc]
    by_cases hj : j = i₀
    · subst hj
      constructor <;> linarith [hy.1.1, hy.1.2, abs_nonneg x₀, abs_nonneg x₁, neg_abs_le x₀,
        le_abs_self x₁]
    · have h1 := hsq y j hj
      have h2 := hy.2
      have h3 := sq_nonneg (y j + 1 / 2)
      have h4 := sq_nonneg (y j - 1 / 2)
      constructor <;> linarith [abs_nonneg x₀, abs_nonneg x₁]
  have hmemK : ∀ t ∈ Ioo α' β', t • Pi.single i₀ (1 : ℝ) ∈ K := by
    intro t ht
    rw [hKdef]
    refine ⟨?_, ?_⟩
    · rw [hsingle, ite_eq_left rfl]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hoffe]; positivity
  refine ⟨F, K, t₁, t₂, hFc, hKc, ?_, ?_, ?_, ht₁₂, hmemK t₁ ⟨ht₁, by linarith⟩,
    hmemK t₂ ⟨by linarith, ht₂⟩, ?_, hcrit, hsep₁, hsep₂, ?_, ?_⟩
  · intro y hy
    rw [hKdef] at hy
    exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  · intro y hy
    rw [hFy]
    by_cases hx : y i₀ ∈ Icc x₀ x₁
    · have h : 2 * T < offAxisSq i₀ y := by
        by_contra h
        rw [not_lt] at h
        exact hy (by rw [hKdef]; exact ⟨hx, h⟩)
      rw [ha0' _ (by linarith), hb0 _ h.le]
      ring
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      have hs' : s (y i₀) = 0 := hs0 _ fun hm => by
        rcases hx with hx | hx
        · linarith [hm.1]
        · linarith [hm.2]
      have hg' : γ (y i₀) = 0 := by
        rcases hx with hx | hx
        · exact hγ0l _ hx.le
        · exact hγ0r _ hx.le
      rw [hs', hg']
      ring
  · intro y hy
    rw [hKdef] at hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hy
    have e1 : |s (y i₀) * a (offAxisSq i₀ y)| < S := by
      rw [abs_mul, abs_of_nonneg (hann _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hale _)).trans_lt (hsS _)
    have e2 : |γ (y i₀) * diagQuad i₀ w y * b (offAxisSq i₀ y)| ≤ 2 * T := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hγnn _), abs_of_nonneg (hbnn _)]
      calc γ (y i₀) * |diagQuad i₀ w y| * b (offAxisSq i₀ y) ≤ 1 * (2 * T) * 1 :=
            mul_le_mul (mul_le_mul (hγle _) ((hQle y).trans h3) (abs_nonneg _) zero_le_one)
              (hble _) (hbnn _) (by positivity)
        _ = 2 * T := by ring
    have e1' := abs_lt.mp e1
    have e2' := abs_le.mp e2
    rw [hFy]
    constructor <;> linarith
  · rw [hFe, hFe]; exact hgap
  · rw [hsig₁, hJ, ite_eq_left hg₁]
  · rw [hsig₂, hJ, ite_eq_right (not_lt.mpr hg₂.le), add_zero]

theorem exists_smooth_two_critical_model {l : ℕ} (hl : l < n) (i₀ : Fin n) {α β ρ : ℝ} (hρ : 0 < ρ)
    (hαβ : α < β) :
    ∃ (F : (Fin n → ℝ) → ℝ) (K : Set (Fin n → ℝ)) (t₁ t₂ : ℝ),
      ContDiff ℝ ∞ F ∧ IsCompact K ∧
      K ⊆ {y | (∀ j, j ≠ i₀ → |y j| < ρ) ∧ α < y i₀ ∧ y i₀ < β} ∧
      (∀ y, y ∉ K → F y = y i₀) ∧ (∀ y ∈ K, α < F y ∧ F y < β) ∧ t₁ < t₂ ∧
      t₁ • Pi.single i₀ (1 : ℝ) ∈ K ∧ t₂ • Pi.single i₀ (1 : ℝ) ∈ K ∧
      F (t₂ • Pi.single i₀ (1 : ℝ)) < F (t₁ • Pi.single i₀ (1 : ℝ)) ∧
      (∀ y, fderiv ℝ F y = 0 ↔
        y = t₁ • Pi.single i₀ (1 : ℝ) ∨ y = t₂ • Pi.single i₀ (1 : ℝ)) ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ))) = l + 1 ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ))) = l := by
  obtain ⟨F₀, K₀, t₁, t₂, hF₀, hK₀, hK₀s, hF₀off, hF₀K, ht, ht₁, ht₂, hgap, hcr, hsep₁, hsep₂,
    hsig₁, hsig₂⟩ := exists_two_critical_model_fat hl i₀ hαβ
  obtain ⟨C, hC⟩ := hK₀.exists_bound_of_continuousOn (f := fun y : Fin n → ℝ => y)
    continuousOn_id
  set μ : ℝ := (|C| + 1) / ρ with hμ
  have hμpos : 0 < μ := by positivity
  let d : Fin n → ℝ := fun j => if j = i₀ then 1 else μ
  have hdpos : ∀ j, 0 < d j := by
    intro j
    by_cases hj : j = i₀
    · simp [d, hj]
    · simp only [d, hj, ite_false]; exact hμpos
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => d j • ContinuousLinearMap.proj j
  let B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => (d j)⁻¹ • ContinuousLinearMap.proj j
  have hA : ∀ y j, A y j = d j * y j := fun y j => by simp [A]
  have hB : ∀ y j, B y j = (d j)⁻¹ * y j := fun y j => by simp [B]
  have hBA : ∀ y, B (A y) = y := by
    intro y; funext j; rw [hB, hA]; field_simp [(hdpos j).ne']
  have hAB : ∀ y, A (B y) = y := by
    intro y; funext j; rw [hA, hB]; field_simp [(hdpos j).ne']
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.equivOfInverse A B hBA hAB
  have hAe : ∀ t : ℝ, A (t • Pi.single i₀ (1 : ℝ)) = t • Pi.single i₀ (1 : ℝ) := by
    intro t; funext j; rw [hA]
    by_cases hj : j = i₀
    · subst hj; simp [d]
    · simp [hj]
  have hAi : ∀ y, A y i₀ = y i₀ := by intro y; rw [hA]; simp [d]
  have hHess : ∀ x : Fin n → ℝ, fderiv ℝ F₀ (A x) = 0 →
      ((QuadraticMap.associated (R := ℝ) (DifferentialGeometry.Topology.Morse.chartHessianAt (F₀ ∘ A) x)).SeparatingLeft ↔
        (QuadraticMap.associated (R := ℝ) (DifferentialGeometry.Topology.Morse.chartHessianAt F₀ (A x))).SeparatingLeft) ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt (F₀ ∘ A) x) = sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F₀ (A x)) := by
    intro x hx
    have hF₀x : ContDiffAt ℝ 2 F₀ (A x) := (hF₀.of_le MorseExistence.two_le_infty).contDiffAt
    have hAx : ContDiffAt ℝ 2 (⇑A) x := A.contDiff.contDiffAt
    have hBx : ContDiffAt ℝ 2 (⇑B) (A x) := B.contDiff.contDiffAt
    refine ⟨MorseExistence.separatingLeft_chartHessianAt_comp_iff hF₀x hAx hBx
      (Eventually.of_forall fun y => hBA y) (Eventually.of_forall fun y => hAB y) hx, ?_⟩
    apply QuadraticMap.Equivalent.sigNeg_eq
    refine ⟨{ e.toLinearEquiv with map_app' := ?_ }⟩
    intro v
    change (fderiv ℝ (fderiv ℝ F₀) (A x)) (A v) (A v) =
      (fderiv ℝ (fderiv ℝ (F₀ ∘ A)) x) v v
    rw [MorseExistence.fderiv_fderiv_comp_of_fderiv_eq_zero hF₀x hAx hx, A.fderiv]
  refine ⟨F₀ ∘ A, A ⁻¹' K₀, t₁, t₂, hF₀.comp A.contDiff, ?_, ?_, ?_, ?_, ht, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact e.toHomeomorph.isCompact_preimage.2 hK₀
  · intro y hy
    have h1 := hK₀s hy
    simp only [Set.mem_ofPred_eq, hAi] at h1
    refine ⟨fun j hj => ?_, h1.1, h1.2⟩
    have h2 : ‖A y j‖ ≤ C := (norm_le_pi_norm (A y) j).trans (hC _ hy)
    rw [hA, Real.norm_eq_abs] at h2
    have hdj : d j = μ := by simp [d, hj]
    rw [hdj, abs_mul, abs_of_pos hμpos] at h2
    have h3 : μ * |y j| < μ * ρ := by
      rw [hμ, div_mul_cancel₀ _ hρ.ne']
      linarith [le_abs_self C]
    exact lt_of_mul_lt_mul_left h3 hμpos.le
  · intro y hy
    simp only [Function.comp_apply]
    rw [hF₀off _ hy, hAi]
  · intro y hy
    exact hF₀K _ hy
  · change A _ ∈ K₀; rw [hAe]; exact ht₁
  · change A _ ∈ K₀; rw [hAe]; exact ht₂
  · simp only [Function.comp_apply, hAe]; exact hgap
  · intro y
    have hfd : fderiv ℝ (F₀ ∘ A) y = (fderiv ℝ F₀ (A y)).comp (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
      rw [fderiv_comp y ((hF₀.differentiable (by simp)) _) A.differentiableAt, A.fderiv]
    rw [hfd]
    have hiff : (fderiv ℝ F₀ (A y)).comp (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = 0 ↔
        fderiv ℝ F₀ (A y) = 0 := by
      constructor
      · intro H
        ext v
        have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (B v)) H
        simpa [hAB] using this
      · intro H; rw [H]; rfl
    rw [hiff, hcr]
    have hinj : ∀ t : ℝ, A y = t • Pi.single i₀ (1 : ℝ) ↔ y = t • Pi.single i₀ (1 : ℝ) := by
      intro t
      constructor
      · intro H
        have hBt := hBA (t • Pi.single i₀ (1 : ℝ))
        rw [hAe] at hBt
        rw [← hBA y, H, hBt]
      · intro H; rw [H, hAe]
    rw [hinj, hinj]
  · have hx := (hcr (A (t₁ • Pi.single i₀ (1 : ℝ)))).2 (Or.inl (hAe t₁))
    rw [(hHess _ hx).1, hAe]; exact hsep₁
  · have hx := (hcr (A (t₂ • Pi.single i₀ (1 : ℝ)))).2 (Or.inr (hAe t₂))
    rw [(hHess _ hx).1, hAe]; exact hsep₂
  · have hx := (hcr (A (t₁ • Pi.single i₀ (1 : ℝ)))).2 (Or.inl (hAe t₁))
    rw [(hHess _ hx).2, hAe]; exact hsig₁
  · have hx := (hcr (A (t₂ • Pi.single i₀ (1 : ℝ)))).2 (Or.inr (hAe t₂))
    rw [(hHess _ hx).2, hAe]; exact hsig₂

end

end DifferentialGeometry.Topology.Morse
