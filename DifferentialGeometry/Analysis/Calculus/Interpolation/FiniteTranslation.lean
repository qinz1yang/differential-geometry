module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_contDiff_strictMono_interpolating_finset {m : ℕ} {t s : Fin m → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) {a b A B : ℝ} (hab : a < b) (hAB : A < B)
    (ht' : ∀ i, t i ∈ Ioo a b) (hs' : ∀ i, s i ∈ Ioo A B) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ StrictMono ρ ∧ (∀ x, 0 < deriv ρ x) ∧
      (∀ x, x ≤ a → ρ x = x + (A - a)) ∧
      (∀ x, b ≤ x → ρ x = x + (B - b)) ∧
      ∃ σ > 0, ∀ i, ∀ x ∈ Icc (t i - σ) (t i + σ), ρ x = x + (s i - t i) := by
  have gap : ∀ a b A B : ℝ, a < b → A < B → ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧
      (∀ x, 0 < deriv G x) ∧ (∀ x, x ≤ a → G x = x + (A - a)) ∧
      (∀ x, b ≤ x → G x = x + (B - b)) := by
    intro a b A B hab hAB
    set e : ℝ := (B - b) - (A - a) with he
    set M : ℝ := max 0 (-e) with hM
    have hM0 : 0 ≤ M := le_max_left _ _
    have hMe : -e ≤ M := le_max_right _ _
    have hMlt : M < b - a := max_lt (by linarith) (by rw [he]; linarith)
    set δ : ℝ := (b - a - M) / 4 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    set φ : ℝ → ℝ := fun u =>
      Real.smoothTransition ((u - a) / δ) * Real.smoothTransition ((b - u) / δ) with hφ
    have hφc : ContDiff ℝ ∞ φ := by
      apply ContDiff.mul
      · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
      · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)
    have hφcont : Continuous φ := hφc.continuous
    have hφ0 : ∀ u, 0 ≤ φ u := fun u =>
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hφ1 : ∀ u, φ u ≤ 1 := fun u =>
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans (by norm_num)
    have hφa : ∀ u, u ≤ a → φ u = 0 := fun u hu => by
      simp only [hφ]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le), zero_mul]
    have hφb : ∀ u, b ≤ u → φ u = 0 := fun u hu => by
      simp only [hφ]
      rw [Real.smoothTransition.zero_of_nonpos (x := (b - u) / δ)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le), mul_zero]
    have hφmid : ∀ u, a + δ ≤ u → u ≤ b - δ → φ u = 1 := fun u h1 h2 => by
      simp only [hφ]
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
      · rw [le_div_iff₀ hδpos]; linarith
      · rw [le_div_iff₀ hδpos]; linarith
    have hII : ∀ x y, IntervalIntegrable φ MeasureTheory.volume x y := fun x y =>
      hφcont.intervalIntegrable x y
    set I : ℝ := ∫ u in a..b, φ u with hI
    have hIge : b - a - 2 * δ ≤ I := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hII a (a + δ)) (hII (a + δ) b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hII (a + δ) (b - δ))
        (hII (b - δ) b)
      have h3 : 0 ≤ ∫ u in a..(a + δ), φ u :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => hφ0 u)
      have h4 : 0 ≤ ∫ u in (b - δ)..b, φ u :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => hφ0 u)
      have h5 : ∫ u in (a + δ)..(b - δ), φ u = (b - δ) - (a + δ) := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
        · simp
        · intro u hu
          rw [uIcc_of_le (by linarith)] at hu
          exact hφmid u hu.1 hu.2
      linarith
    have hIM : M < I := by linarith
    have hIpos : 0 < I := by linarith
    have hc : -1 < e / I := by rw [lt_div_iff₀ hIpos]; linarith
    have hF : ContDiff ℝ ∞ (fun x => ∫ u in a..x, φ u) := by
      refine contDiff_infty_iff_deriv.2 ⟨fun x =>
        (hφcont.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt, ?_⟩
      rw [show deriv (fun x => ∫ u in a..x, φ u) = φ from funext (Continuous.deriv_integral φ hφcont a)]
      exact hφc
    have hFa : ∀ x, x ≤ a → ∫ u in a..x, φ u = 0 := fun x hx => by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
      · simp
      · intro u hu
        rw [uIcc_of_ge hx] at hu
        exact hφa u hu.2
    have hFb : ∀ x, b ≤ x → ∫ u in a..x, φ u = I := fun x hx => by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hII a b) (hII b x)]
      rw [intervalIntegral.integral_congr (a := b) (b := x) (g := fun _ => (0 : ℝ)) ?_]
      · simp [hI]
      · intro u hu
        rw [uIcc_of_le hx] at hu
        exact hφb u hu.1
    refine ⟨fun x => x + (A - a) + e / I * ∫ u in a..x, φ u, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_id.add contDiff_const).add (contDiff_const.mul hF)
    · intro x
      have hd : HasDerivAt (fun x => x + (A - a) + e / I * ∫ u in a..x, φ u)
          (1 + e / I * φ x) x :=
        ((hasDerivAt_id' x).add_const (A - a)).add
          ((hφcont.integral_hasStrictDerivAt a x).hasDerivAt.const_mul (e / I))
      rw [hd.deriv]
      by_cases hc0 : 0 ≤ e / I
      · nlinarith [mul_nonneg hc0 (hφ0 x)]
      · have : e / I * 1 ≤ e / I * φ x := mul_le_mul_of_nonpos_left (hφ1 x) (by linarith)
        linarith
    · intro x hx
      simp only
      rw [hFa x hx]; ring
    · intro x hx
      simp only
      rw [hFb x hx, div_mul_cancel₀ e hIpos.ne', he]; ring
  have main : ∀ m : ℕ, ∀ (t s : Fin m → ℝ), StrictMono t → StrictMono s →
      ∀ a b A B : ℝ, a < b → A < B → (∀ i, t i ∈ Ioo a b ∧ s i ∈ Ioo A B) →
      ∃ σ > 0, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧
        (∀ x, x ≤ a → ρ x = x + (A - a)) ∧ (∀ x, b ≤ x → ρ x = x + (B - b)) ∧
        ∀ i, ∀ x ∈ Icc (t i - σ) (t i + σ), ρ x = x + (s i - t i) := by
    intro m
    induction m with
    | zero =>
      intro t s _ _ a b A B hab hAB _
      obtain ⟨G, hG, hG', hGa, hGb⟩ := gap a b A B hab hAB
      exact ⟨1, one_pos, G, hG, hG', hGa, hGb, fun i => i.elim0⟩
    | succ m ih =>
      intro t s ht hs a b A B hab hAB hts
      have htt : ∀ j : Fin m, t 0 < t j.succ := fun j => ht (Fin.succ_pos j)
      have hss : ∀ j : Fin m, s 0 < s j.succ := fun j => hs (Fin.succ_pos j)
      obtain ⟨⟨ha0, hb0⟩, ⟨hA0, hB0⟩⟩ := hts 0
      have hev : ∀ᶠ σ₁ in 𝓝 (0 : ℝ), σ₁ < t 0 - a ∧ σ₁ < s 0 - A ∧ σ₁ < b - t 0 ∧
          σ₁ < B - s 0 ∧ ∀ j : Fin m, σ₁ < t j.succ - t 0 ∧ σ₁ < s j.succ - s 0 :=
        (eventually_lt_nhds (sub_pos.2 ha0)).and ((eventually_lt_nhds (sub_pos.2 hA0)).and
          ((eventually_lt_nhds (sub_pos.2 hb0)).and ((eventually_lt_nhds (sub_pos.2 hB0)).and
          (Filter.eventually_all.2 fun j => (eventually_lt_nhds (sub_pos.2 (htt j))).and
            (eventually_lt_nhds (sub_pos.2 (hss j)))))))
      obtain ⟨σ₁, ⟨h1, h2, h3, h4, h5⟩, hσ₁⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hσ₁' : (0 : ℝ) < σ₁ := hσ₁
      obtain ⟨G, hG, hG', hGa, hGb⟩ := gap a (t 0 - σ₁) A (s 0 - σ₁) (by linarith only [h1]) (by linarith only [h2])
      obtain ⟨σ', hσ', ρ', hρ', hρ'', hρ'a, hρ'b, hρ'w⟩ := ih (fun j => t j.succ)
        (fun j => s j.succ) (ht.comp Fin.strictMono_succ) (hs.comp Fin.strictMono_succ)
        (t 0 + σ₁) b (s 0 + σ₁) B (by linarith only [h3]) (by linarith only [h4])
        (fun j => ⟨⟨by linarith only [(h5 j).1], (hts j.succ).1.2⟩,
          ⟨by linarith only [(h5 j).2], (hts j.succ).2.2⟩⟩)
      have hGr : ∀ x, t 0 - σ₁ ≤ x → G x = x + (s 0 - t 0) := fun x hx => by
        rw [hGb x hx]; ring
      have hρ'l : ∀ x, x ≤ t 0 + σ₁ → ρ' x = x + (s 0 - t 0) := fun x hx => by
        rw [hρ'a x hx]; ring
      refine ⟨min σ₁ σ', lt_min hσ₁' hσ', fun x => G x + ρ' x - x - (s 0 - t 0),
        ?_, ?_, ?_, ?_, ?_⟩
      · exact ((hG.add hρ').sub contDiff_id).sub contDiff_const
      · intro x
        have hd : HasDerivAt (fun x => G x + ρ' x - x - (s 0 - t 0))
            (deriv G x + deriv ρ' x - 1) x :=
          ((((hG.differentiable (by simp)) x).hasDerivAt.add
            ((hρ'.differentiable (by simp)) x).hasDerivAt).sub (hasDerivAt_id' x)).sub_const _
        rw [hd.deriv]
        rcases lt_or_ge x (t 0 + σ₁) with hx | hx
        · have : deriv ρ' x = 1 := by
            rw [Filter.EventuallyEq.deriv_eq (f := fun y => y + (s 0 - t 0))]
            · simp
            · filter_upwards [eventually_lt_nhds hx] with y hy using hρ'l y hy.le
          linarith only [hG' x, this]
        · have : deriv G x = 1 := by
            rw [Filter.EventuallyEq.deriv_eq (f := fun y => y + (s 0 - t 0))]
            · simp
            · filter_upwards [eventually_gt_nhds (show t 0 - σ₁ < x by linarith only [hx, hσ₁'])] with y hy
                using hGr y hy.le
          linarith only [hρ'' x, this]
      · intro x hx
        simp only
        rw [hGa x hx, hρ'l x (by linarith)]; ring
      · intro x hx
        simp only
        rw [hGr x (by linarith), hρ'b x hx]; ring
      · intro i
        have hm1 := min_le_left σ₁ σ'
        have hm2 := min_le_right σ₁ σ'
        refine Fin.cases ?_ (fun j => ?_) i
        · intro x hx
          simp only
          rw [hGr x (by linarith only [hx.1, min_le_left σ₁ σ']), hρ'l x (by linarith only [hx.2, min_le_left σ₁ σ'])]; ring
        · intro x hx
          simp only
          rw [hGr x (by linarith [hx.1, (h5 j).1]),
            hρ'w j x ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring
  obtain ⟨σ, hσ, ρ, hρ, hρ', hρa, hρb, hρtr⟩ :=
    main m t s ht hs a b A B hab hAB fun i => ⟨ht' i, hs' i⟩
  exact ⟨ρ, hρ, strictMono_of_deriv_pos hρ', hρ', hρa, hρb, σ, hσ, hρtr⟩

end DifferentialGeometry.Analysis
