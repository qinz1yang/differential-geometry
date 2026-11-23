module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section RiccatiCeilingBody



set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem odeCeiling_le {C M₀ S : ℝ} {g g' : ℝ → ℝ} (hC : 0 ≤ C) (hM₀ : 0 < M₀)
    (hS : C * M₀ * S < 1) (hpos : ∀ s ∈ Icc 0 S, 0 < g s)
    (hder : ∀ s ∈ Icc 0 S, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc 0 S, g' s ≤ C * g s ^ 2) (h0 : g 0 ≤ M₀) :
    ∀ s ∈ Icc 0 S, g s ≤ M₀ / (1 - C * M₀ * s) := by
  have hD : ∀ s ∈ Icc 0 S, HasDerivAt (fun x => (g x)⁻¹ + C * x)
      (-(g' s) / g s ^ 2 + C * 1) s := fun s hs =>
    ((hder s hs).inv (hpos s hs).ne').add ((hasDerivAt_id s).const_mul C)
  have hmono : MonotoneOn (fun x => (g x)⁻¹ + C * x) (Icc 0 S) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 S)
      (f' := fun s => -(g' s) / g s ^ 2 + C * 1) ?_ ?_ ?_
    · intro s hs
      exact (hD s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hD s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' := Ioo_subset_Icc_self hs
      have hg := hpos s hs'
      have hb := hg' s hs'
      have hq : g' s / g s ^ 2 ≤ C := by
        rw [div_le_iff₀ (by positivity)]
        exact hb
      have e : -(g' s) / g s ^ 2 = -(g' s / g s ^ 2) := neg_div _ _
      rw [e]
      linarith
  intro s hs
  have h0mem : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  have hm := hmono h0mem hs hs.1
  simp only [mul_zero, add_zero] at hm
  have hg0 := hpos 0 h0mem
  have hgs := hpos s hs
  have hinv0 : M₀⁻¹ ≤ (g 0)⁻¹ := inv_anti₀ hg0 h0
  have hCs : C * M₀ * s ≤ C * M₀ * S := mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hden : 0 < 1 - C * M₀ * s := by linarith
  have key : (1 - C * M₀ * s) / M₀ ≤ (g s)⁻¹ := by
    have e : (1 - C * M₀ * s) / M₀ = M₀⁻¹ - C * s := by
      field_simp
    rw [e]
    linarith
  have key2 : 1 - C * M₀ * s ≤ (g s)⁻¹ * M₀ := (div_le_iff₀ hM₀).1 key
  rw [le_div_iff₀ hden]
  calc g s * (1 - C * M₀ * s) ≤ g s * ((g s)⁻¹ * M₀) :=
        mul_le_mul_of_nonneg_left key2 hgs.le
    _ = M₀ := by field_simp

theorem odeCeiling_double {C M₀ : ℝ} {g g' : ℝ → ℝ} (hC : 0 < C) (hM₀ : 0 < M₀)
    (hpos : ∀ s ∈ Icc 0 (1 / (2 * C * M₀)), 0 < g s)
    (hder : ∀ s ∈ Icc 0 (1 / (2 * C * M₀)), HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc 0 (1 / (2 * C * M₀)), g' s ≤ C * g s ^ 2) (h0 : g 0 ≤ M₀) :
    ∀ s ∈ Icc 0 (1 / (2 * C * M₀)), g s ≤ 2 * M₀ := by
  have hS : C * M₀ * (1 / (2 * C * M₀)) = 1 / 2 := by
    field_simp
  have hS1 : C * M₀ * (1 / (2 * C * M₀)) < 1 := by
    rw [hS]
    norm_num
  intro s hs
  have hb := odeCeiling_le hC.le hM₀ hS1 hpos hder hg' h0 s hs
  have hCs : C * M₀ * s ≤ 1 / 2 := by
    rw [← hS]
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hden : 1 / 2 ≤ 1 - C * M₀ * s := by linarith
  have h2 : M₀ / (1 - C * M₀ * s) ≤ M₀ / (1 / 2) :=
    div_le_div_of_nonneg_left hM₀.le (by norm_num) hden
  have e : M₀ / (1 / 2) = 2 * M₀ := by ring
  linarith

theorem odeCeiling_sharp {C M₀ : ℝ} (hC : 0 < C) (hM₀ : 0 < M₀) :
    M₀ / (1 - C * M₀ * 0) = M₀ ∧
    (∀ s : ℝ, C * M₀ * s < 1 → 0 < M₀ / (1 - C * M₀ * s) ∧
      HasDerivAt (fun x => M₀ / (1 - C * M₀ * x)) (C * (M₀ / (1 - C * M₀ * s)) ^ 2) s) ∧
    (∀ S : ℝ, C * M₀ * S < 1 → ∀ s ∈ Icc 0 S,
      M₀ / (1 - C * M₀ * s) ≤ M₀ / (1 - C * M₀ * S)) ∧
    ¬ ∃ M : ℝ, ∀ s ∈ Ico 0 (1 / (C * M₀)), M₀ / (1 - C * M₀ * s) ≤ M := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro s hs
    have hden : 0 < 1 - C * M₀ * s := by linarith
    refine ⟨div_pos hM₀ hden, ?_⟩
    have hd : HasDerivAt (fun x => 1 - C * M₀ * x) (-(C * M₀ * 1)) s :=
      ((hasDerivAt_id s).const_mul (C * M₀)).const_sub 1
    have hq := (hasDerivAt_const s M₀).div hd hden.ne'
    convert hq using 1
    field_simp
    ring
  · intro S hS s hs
    have hCs : C * M₀ * s ≤ C * M₀ * S := mul_le_mul_of_nonneg_left hs.2 (by positivity)
    have hden : 0 < 1 - C * M₀ * S := by linarith
    exact div_le_div_of_nonneg_left hM₀.le hden (by linarith)
  · rintro ⟨M, hM⟩
    set ε : ℝ := M₀ / (2 * (|M| + M₀)) with hε
    have hMa : 0 ≤ |M| := abs_nonneg M
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 / 2 := by
      rw [hε, div_le_iff₀ (by positivity)]
      linarith
    set s : ℝ := (1 - ε) / (C * M₀) with hs
    have hCM : 0 < C * M₀ := mul_pos hC hM₀
    have hsC : C * M₀ * s = 1 - ε := by
      rw [hs]
      field_simp
    have hs0 : 0 ≤ s := by
      rw [hs]
      exact div_nonneg (by linarith) hCM.le
    have hs1 : s < 1 / (C * M₀) := by
      rw [hs]
      exact div_lt_div_of_pos_right (by linarith) hCM
    have hb := hM s ⟨hs0, hs1⟩
    rw [hsC, show 1 - (1 - ε) = ε by ring, hε] at hb
    have e : M₀ / (M₀ / (2 * (|M| + M₀))) = 2 * (|M| + M₀) := by
      field_simp
    rw [e] at hb
    have hMle : M ≤ |M| := le_abs_self M
    linarith

end DifferentialGeometry.Analysis.ODE
end
end RiccatiCeilingBody


section RiccatiBlowupBody



set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

def riccatiSat (C R₀ t : ℝ) (v : ℝ) : ℝ := R₀ / (1 - C * R₀ * (t - v))

def riccatiBlowup (C R₀ t : ℝ) : ℝ := t - 1 / (C * R₀)

theorem riccatiSat_at_t (C R₀ t : ℝ) : riccatiSat C R₀ t t = R₀ := by
  simp [riccatiSat]

theorem riccatiSat_den_pos {C R₀ t v : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀)
    (hv : riccatiBlowup C R₀ t < v) : 0 < 1 - C * R₀ * (t - v) := by
  have hCR : 0 < C * R₀ := mul_pos hC hR₀
  unfold riccatiBlowup at hv
  have h1 : t - v < 1 / (C * R₀) := by linarith
  have h2 : C * R₀ * (t - v) < C * R₀ * (1 / (C * R₀)) := mul_lt_mul_of_pos_left h1 hCR
  rw [mul_one_div_cancel hCR.ne'] at h2
  linarith

theorem riccatiSat_hasDerivAt {C R₀ t v : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀)
    (hv : riccatiBlowup C R₀ t < v) :
    HasDerivAt (riccatiSat C R₀ t) (-(C * riccatiSat C R₀ t v ^ 2)) v := by
  have hden := riccatiSat_den_pos hC hR₀ hv
  have hd : HasDerivAt (fun w : ℝ => 1 - C * R₀ * (t - w)) (C * R₀) v := by
    have h := (HasDerivAt.const_mul (C * R₀) (hasDerivAt_id v)).add_const (1 - C * R₀ * t)
    have hfun : (fun w : ℝ => 1 - C * R₀ * (t - w)) =
        (fun w : ℝ => C * R₀ * id w + (1 - C * R₀ * t)) := by
      funext w
      simp only [id]
      ring
    rw [hfun]
    simpa using h
  have hq := (hasDerivAt_const v R₀).div hd hden.ne'
  unfold riccatiSat
  convert hq using 1
  field_simp
  ring

theorem riccatiSat_pos {C R₀ t v : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀)
    (hv : riccatiBlowup C R₀ t < v) : 0 < riccatiSat C R₀ t v :=
  div_pos hR₀ (riccatiSat_den_pos hC hR₀ hv)

theorem riccatiSat_tendsto_atTop {C R₀ t : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀) :
    Tendsto (riccatiSat C R₀ t) (𝓝[>] riccatiBlowup C R₀ t) atTop := by
  have hCR : 0 < C * R₀ := mul_pos hC hR₀
  set d : ℝ → ℝ := fun w => 1 - C * R₀ * (t - w) with hd_def
  have hd0 : d (riccatiBlowup C R₀ t) = 0 := by
    simp only [hd_def, riccatiBlowup]
    field_simp
    ring
  have hcont : Continuous d := by
    simp only [hd_def]
    fun_prop
  have hlim : Tendsto d (𝓝[>] riccatiBlowup C R₀ t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := hcont.tendsto (riccatiBlowup C R₀ t)
      rw [hd0] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact riccatiSat_den_pos hC hR₀ hw
  have hinv := (tendsto_inv_nhdsGT_zero).comp hlim
  have hmul := hinv.const_mul_atTop hR₀
  refine hmul.congr ?_
  intro w
  simp [riccatiSat, hd_def, div_eq_mul_inv]

theorem riccati_no_uniform_bound {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀) (t B : ℝ) :
    ∃ v : ℝ, v < t ∧ (t - v) * R₀ < 1 / C ∧ B < riccatiSat C R₀ t v ∧
      riccatiSat C R₀ t t = R₀ ∧
      ∀ w ∈ Icc v t, 0 < riccatiSat C R₀ t w ∧
        HasDerivAt (riccatiSat C R₀ t) (-(C * riccatiSat C R₀ t w ^ 2)) w := by
  have hCR : 0 < C * R₀ := mul_pos hC hR₀
  set v₀ := riccatiBlowup C R₀ t with hv₀
  have hv₀t : v₀ < t := by
    simp only [hv₀, riccatiBlowup]
    have : 0 < 1 / (C * R₀) := by positivity
    linarith
  have hev := (riccatiSat_tendsto_atTop (t := t) hC hR₀).eventually_gt_atTop B
  have hev2 : ∀ᶠ w in 𝓝[>] v₀, w ∈ Ioo v₀ t := Ioo_mem_nhdsGT hv₀t
  obtain ⟨v, hvB, hvI⟩ := (hev.and hev2).exists
  refine ⟨v, hvI.2, ?_, hvB, riccatiSat_at_t C R₀ t, ?_⟩
  · have h1 : t - v < 1 / (C * R₀) := by
      have := hvI.1
      simp only [hv₀, riccatiBlowup] at this
      linarith
    have h2 : (t - v) * R₀ < 1 / (C * R₀) * R₀ := mul_lt_mul_of_pos_right h1 hR₀
    have h3 : 1 / (C * R₀) * R₀ = 1 / C := by field_simp
    linarith
  · intro w hw
    have hw0 : v₀ < w := hvI.1.trans_le hw.1
    exact ⟨riccatiSat_pos hC hR₀ hw0, riccatiSat_hasDerivAt hC hR₀ hw0⟩

end DifferentialGeometry.Analysis.ODE
end
end RiccatiBlowupBody


section RiccatiModelBody

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

noncomputable def parabolicScalarModel (Q c : Real) (r : Real) : Real := Q / (1 - c * r) ^ 2

theorem parabolicScalarModel_step_le {Q c r δ : Real} (hQ : 0 < Q) (hc : 0 < c)
    (hclt : c < Real.sqrt Q) (hr : c * r < 1)
    (hstep : δ ≤ 1 / Real.sqrt (parabolicScalarModel Q c r)) :
    parabolicScalarModel Q c (r + δ) ≤
      (1 - c / Real.sqrt Q)⁻¹ ^ 2 * parabolicScalarModel Q c r := by
  have ha : 0 < 1 - c * r := by linarith
  have hspos : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hs : 0 < 1 - c / Real.sqrt Q := by
    have h := (div_lt_one hspos).2 hclt
    linarith
  have hroot : 1 / Real.sqrt (parabolicScalarModel Q c r) = (1 - c * r) / Real.sqrt Q := by
    have hsq : Real.sqrt ((1 - c * r) ^ 2) = 1 - c * r := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos ha]
    rw [parabolicScalarModel, one_div, Real.sqrt_div hQ.le ((1 - c * r) ^ 2), hsq]
    rw [inv_div]
  have hδ : δ ≤ (1 - c * r) / Real.sqrt Q := by rw [← hroot]; exact hstep
  have hprod : 0 < (1 - c * r) * (1 - c / Real.sqrt Q) := mul_pos ha hs
  have hkey : (1 - c * r) * (1 - c / Real.sqrt Q) ≤ 1 - c * (r + δ) := by
    have h1 : (1 - c * r) * (c / Real.sqrt Q) = c * ((1 - c * r) / Real.sqrt Q) := by
      field_simp
    have h2 : c * δ ≤ c * ((1 - c * r) / Real.sqrt Q) :=
      mul_le_mul_of_nonneg_left hδ hc.le
    nlinarith [h1, h2]
  have hsq2 : ((1 - c * r) * (1 - c / Real.sqrt Q)) ^ 2 ≤ (1 - c * (r + δ)) ^ 2 :=
    pow_le_pow_left₀ hprod.le hkey 2
  calc parabolicScalarModel Q c (r + δ)
      = Q / (1 - c * (r + δ)) ^ 2 := rfl
    _ ≤ Q / ((1 - c * r) * (1 - c / Real.sqrt Q)) ^ 2 :=
        div_le_div_of_nonneg_left hQ.le (pow_pos hprod 2) hsq2
    _ = (1 - c / Real.sqrt Q)⁻¹ ^ 2 * parabolicScalarModel Q c r := by
        rw [parabolicScalarModel]
        field_simp

theorem parabolicScalarModel_unbounded {Q c B : Real} (hQ : 0 < Q) (hc : 0 < c)
    (hB : 0 < B) :
    ∃ δ : Real, 0 ≤ δ ∧ c * δ < 1 ∧ B < parabolicScalarModel Q c δ := by
  have hBQ : 0 < Q / B := div_pos hQ hB
  have htpos : 0 < min (1 / 2) (Real.sqrt (Q / B) / 2) :=
    lt_min (by norm_num) (by positivity)
  have ht1 : min (1 / 2) (Real.sqrt (Q / B) / 2) ≤ 1 / 2 := min_le_left _ _
  have ht3 : min (1 / 2) (Real.sqrt (Q / B) / 2) ≤ Real.sqrt (Q / B) / 2 := min_le_right _ _
  refine ⟨(1 - min (1 / 2) (Real.sqrt (Q / B) / 2)) / c, ?_, ?_, ?_⟩
  · exact div_nonneg (by linarith [ht1]) hc.le
  · rw [mul_div_cancel₀ _ (ne_of_gt hc)]
    linarith
  · have hval : parabolicScalarModel Q c ((1 - min (1 / 2) (Real.sqrt (Q / B) / 2)) / c) =
        Q / (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 := by
      rw [parabolicScalarModel]
      congr 2
      field_simp
      ring
    rw [hval]
    have hsqt : (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 ≤ Q / (4 * B) := by
      have h4 : (Real.sqrt (Q / B)) ^ 2 = Q / B := Real.sq_sqrt hBQ.le
      have h : (Real.sqrt (Q / B) / 2) ^ 2 = Q / (4 * B) := by
        rw [div_pow, h4]
        ring
      calc (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2
          ≤ (Real.sqrt (Q / B) / 2) ^ 2 := pow_le_pow_left₀ htpos.le ht3 2
        _ = Q / (4 * B) := h
    have hpos2 : 0 < (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 := pow_pos htpos 2
    have hmul : (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 * (4 * B) ≤ Q :=
      (le_div_iff₀ (by positivity : (0 : Real) < 4 * B)).mp hsqt
    rw [lt_div_iff₀ hpos2]
    nlinarith [hmul, hB, hQ, hpos2]

theorem parabolicScalarModel_reach {Q c : Real} (hQ : 0 < Q) (hclt : c < Real.sqrt Q) :
    (1 - (Real.sqrt ((1 - c / Real.sqrt Q)⁻¹ ^ 2))⁻¹)⁻¹ = Real.sqrt Q / c := by
  have hspos : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hs : 0 < 1 - c / Real.sqrt Q := by
    have h := (div_lt_one hspos).2 hclt
    linarith
  have hroot : Real.sqrt ((1 - c / Real.sqrt Q)⁻¹ ^ 2) = (1 - c / Real.sqrt Q)⁻¹ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.2 hs)]
  rw [hroot, inv_inv]
  have hsub : 1 - (1 - c / Real.sqrt Q) = c / Real.sqrt Q := by ring
  rw [hsub, inv_div]

theorem parabolicScalarModel_sharp {Q c : Real} (hQ : 0 < Q) (hc : 0 < c)
    (hclt : c < Real.sqrt Q) :
    (∀ r δ : Real, c * r < 1 → δ ≤ 1 / Real.sqrt (parabolicScalarModel Q c r) →
        parabolicScalarModel Q c (r + δ) ≤
          (1 - c / Real.sqrt Q)⁻¹ ^ 2 * parabolicScalarModel Q c r) ∧
      (1 - (Real.sqrt ((1 - c / Real.sqrt Q)⁻¹ ^ 2))⁻¹)⁻¹ = Real.sqrt Q / c ∧
        ∀ A : Real, Real.sqrt Q / c ≤ A →
          ¬ ∃ C : Real, ∀ δ : Real, 0 ≤ δ → δ < A / Real.sqrt Q →
            parabolicScalarModel Q c δ ≤ C := by
  refine ⟨fun r δ hr hstep => parabolicScalarModel_step_le hQ hc hclt hr hstep,
    parabolicScalarModel_reach hQ hclt, ?_⟩
  intro A hA ⟨C, hC⟩
  have hspos : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hAc : Real.sqrt Q ≤ A * c := (div_le_iff₀ hc).mp hA
  have hmul : A / Real.sqrt Q * c = A * c / Real.sqrt Q := by field_simp
  have h1c : 1 / c ≤ A / Real.sqrt Q := by
    rw [div_le_iff₀ hc, hmul]
    exact (le_div_iff₀ hspos).mpr (by simpa using hAc)
  obtain ⟨δ, hδ0, hδc, hδB⟩ :=
    parabolicScalarModel_unbounded (B := max C 0 + 1) hQ hc
      (by have h : (0 : Real) ≤ max C 0 := le_max_right C 0; linarith)
  have hδlt : δ < A / Real.sqrt Q := by
    have hlt : δ < 1 / c := by
      rw [lt_div_iff₀ hc]
      linarith
    linarith
  exact absurd (hC δ hδ0 hδlt)
    (not_le.2 (lt_of_le_of_lt (le_trans (le_max_left C 0) (by linarith)) hδB))

end DifferentialGeometry.Analysis.ODE
end
end RiccatiModelBody


noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set

private theorem eq_const_of_hasDerivAt_zero_on_Iic {f : Real -> Real}
    (hcont : ContinuousOn f (Iic 0))
    (hderiv : forall s, s < 0 -> HasDerivAt f 0 s) {t : Real} (ht : t <= 0) :
    f t = f 0 := by
  have hdiff : DifferentiableOn Real f (interior (Iic 0)) := by
    intro s hs
    exact (hderiv s (by simpa only [interior_Iic, mem_Iio] using hs)).differentiableAt.differentiableWithinAt
  have hzero (s : Real) (hs : s ∈ interior (Iic 0)) : deriv f s = 0 :=
    (hderiv s (by simpa only [interior_Iic, mem_Iio] using hs)).deriv
  have hm := monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont hdiff
    (fun s hs => by rw [hzero s hs])
  have ha := antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont hdiff
    (fun s hs => by rw [hzero s hs])
  exact le_antisymm (hm ht (by simp) ht) (ha ht (by simp) ht)

theorem eq_div_one_sub_mul_of_hasDerivAt_mul_sq {a : Real} {f : Real -> Real}
    (hcont : ContinuousOn f (Iic 0)) (hpos : forall t, t <= 0 -> 0 < f t)
    (hderiv : forall t, t < 0 -> HasDerivAt f (a * f t ^ 2) t) :
    forall t, t <= 0 -> f t = f 0 / (1 - a * f 0 * t) := by
  have hf0 : 0 < f 0 := hpos 0 le_rfl
  intro t ht
  let q : Real -> Real := fun s => (f s)⁻¹ + a * s
  have hqcont : ContinuousOn q (Iic 0) :=
    (hcont.inv₀ (fun s hs => (hpos s hs).ne')).add
      (continuous_const.mul continuous_id).continuousOn
  have hqderiv (s : Real) (hs : s < 0) : HasDerivAt q 0 s := by
    have h := ((hderiv s hs).inv (hpos s hs.le).ne').add
      ((hasDerivAt_id s).const_mul a)
    have hc : -(a * f s ^ 2) / f s ^ 2 + a * 1 = 0 := by
      field_simp [(hpos s hs.le).ne']
      ring
    exact h.congr_deriv hc
  have hq := eq_const_of_hasDerivAt_zero_on_Iic hqcont hqderiv ht
  have htpos := hpos t ht
  dsimp only [q] at hq
  simp only [mul_zero, add_zero, inv_eq_one_div] at hq
  have hinv : 1 / f t = 1 / f 0 - a * t := by linarith
  have hden : 0 < 1 - a * f 0 * t := by
    have hmul : f 0 * (1 / f 0 - a * t) = 1 - a * f 0 * t := by
      field_simp [hf0.ne']
    rw [← hmul]
    exact mul_pos hf0 (by rw [← hinv]; simpa [one_div] using inv_pos.mpr htpos)
  apply (eq_div_iff hden.ne').mpr
  have hm := congrArg (fun r : Real => r * f t) hinv
  field_simp [htpos.ne', hf0.ne'] at hm ⊢
  linarith

end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis

open Set

theorem le_of_abs_inv_max_sub_inv_max_le {q Qend Qcap R Rlast L : Real}
    (hq : 0 < q) (hqend : q <= Qend) (hendcap : Qend <= Qcap)
    (hlast : Rlast <= Qend)
    (hrec : |(max q R)⁻¹ - (max q Rlast)⁻¹| <= L)
    (hbudget : L <= Qend⁻¹ - Qcap⁻¹) : R <= Qcap := by
  have hend : 0 < Qend := hq.trans_le hqend
  have hcap : 0 < Qcap := hend.trans_le hendcap
  have hinv : Qend⁻¹ <= (max q Rlast)⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqend hlast)
  have hlo : Qcap⁻¹ <= (max q R)⁻¹ := by linarith [(abs_le.mp hrec).1]
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ hcap (hq.trans_le (le_max_left _ _))).mp hlo)

theorem lt_of_abs_inv_max_sub_inv_max_lt {q Qend Qcap R Rlast L : Real}
    (hq : 0 < q) (hqend : q <= Qend) (hendcap : Qend <= Qcap)
    (hlast : Rlast <= Qend)
    (hrec : |(max q R)⁻¹ - (max q Rlast)⁻¹| <= L)
    (hbudget : L < Qend⁻¹ - Qcap⁻¹) : R < Qcap := by
  have hend : 0 < Qend := hq.trans_le hqend
  have hcap : 0 < Qcap := hend.trans_le hendcap
  have hinv : Qend⁻¹ <= (max q Rlast)⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqend hlast)
  have hlo : Qcap⁻¹ < (max q R)⁻¹ := by linarith [(abs_le.mp hrec).1]
  exact (le_max_right _ _).trans_lt
    ((inv_lt_inv₀ hcap (hq.trans_le (le_max_left _ _))).mp hlo)

end DifferentialGeometry.Analysis
