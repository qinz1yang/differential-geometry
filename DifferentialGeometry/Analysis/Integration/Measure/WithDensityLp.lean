module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.ENNReal.Inv

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace DifferentialGeometry
namespace Analysis

theorem eLpNorm_withDensity_le_of_le_on_support
    {X : Type*} [MeasurableSpace X]
    {nu : Measure X} {rho : X → ℝ≥0∞} {f : X → ℝ} {p : ℝ≥0∞} {D : ℝ}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hD : 0 < D) (hrho : AEMeasurable rho nu)
    (h : ∀ᵐ x ∂nu, f x ≠ 0 → rho x ≤ ENNReal.ofReal D) :
    eLpNorm f p (nu.withDensity rho) ≤
      ENNReal.ofReal (D ^ (1 / p.toReal)) * eLpNorm f p nu := by
  classical
  have hp_ne_zero : p ≠ 0 := by
    intro hp0
    rw [hp0] at hp
    exact absurd hp (by norm_num)
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  have hfactor_ne_zero : ENNReal.ofReal (D ^ (1 / p.toReal)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)).ne'
  set g : X → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p.toReal with hg_def
  have h_ae : ∀ᵐ x ∂nu, rho x * g x ≤ ENNReal.ofReal D * g x := by
    filter_upwards [h] with x hx
    by_cases hfx : f x = 0
    · rw [hg_def]
      simp [hfx, ENNReal.zero_rpow_of_pos hp_toReal_pos]
    · simpa [mul_comm] using mul_le_mul_left (hx hfx) (g x)
  have hI1_le : ∫⁻ x, g x ∂(nu.withDensity rho) ≤ ∫⁻ x, rho x * g x ∂nu := by
    let rho' := hrho.mk rho
    have hrho'_meas : Measurable rho' := hrho.measurable_mk
    have hwd : nu.withDensity rho = nu.withDensity rho' :=
      withDensity_congr_ae hrho.ae_eq_mk
    rw [hwd]
    calc
      ∫⁻ x, g x ∂(nu.withDensity rho') ≤ ∫⁻ x, rho' x * g x ∂nu :=
        lintegral_withDensity_le_lintegral_mul nu hrho'_meas g
      _ = ∫⁻ x, rho x * g x ∂nu := by
        refine lintegral_congr_ae ?_
        filter_upwards [hrho.ae_eq_mk] with x hx
        rw [hx]
  have hI2 : ∫⁻ x, rho x * g x ∂nu ≤ ENNReal.ofReal D * ∫⁻ x, g x ∂nu := by
    calc
      ∫⁻ x, rho x * g x ∂nu ≤ ∫⁻ x, ENNReal.ofReal D * g x ∂nu :=
        lintegral_mono_ae h_ae
      _ = ENNReal.ofReal D * ∫⁻ x, g x ∂nu :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  by_cases hf1 : AEStronglyMeasurable f (nu.withDensity rho)
  · by_cases hf2 : AEStronglyMeasurable f nu
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top hf1,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top hf2]
      have hle : (∫⁻ x, g x ∂(nu.withDensity rho)) ≤
          ENNReal.ofReal D * ∫⁻ x, g x ∂nu := hI1_le.trans hI2
      calc
        (∫⁻ x, g x ∂(nu.withDensity rho)) ^ (1 / p.toReal) ≤
            (ENNReal.ofReal D * ∫⁻ x, g x ∂nu) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hle (by positivity)
        _ = (ENNReal.ofReal D) ^ (1 / p.toReal) *
              (∫⁻ x, g x ∂nu) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal (D ^ (1 / p.toReal)) *
              (∫⁻ x, g x ∂nu) ^ (1 / p.toReal) := by
          rw [ENNReal.ofReal_rpow_of_pos hD]
    · rw [eLpNorm_of_not_aestronglyMeasurable hf2, ENNReal.mul_top hfactor_ne_zero]
      exact le_top
  · have hf2 : ¬ AEStronglyMeasurable f nu := by
      intro h2
      exact hf1 (h2.mono_ac (withDensity_absolutelyContinuous nu rho))
    rw [eLpNorm_of_not_aestronglyMeasurable hf1,
      eLpNorm_of_not_aestronglyMeasurable hf2, ENNReal.mul_top hfactor_ne_zero]

namespace Integration.Measure

theorem eLpNorm_le_const_mul_eLpNorm_of_density_bounds
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {mu : Measure X} {nu : Measure Y} (e : X ≃ᵐ Y)
    {d : Y → ℝ≥0∞} {a b : ℝ≥0∞}
    (hmu : mu = Measure.map e.symm (nu.withDensity d))
    (ha : a ≠ 0) (hb : b ≠ ⊤)
    (hlo : ∀ᵐ y ∂nu, a ≤ d y) (hhi : ∀ᵐ y ∂nu, d y ≤ b)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ u : X → ℝ,
      eLpNorm u p mu ≤ ENNReal.ofReal C * eLpNorm (u ∘ e.symm) p nu ∧
      eLpNorm (u ∘ e.symm) p nu ≤ ENNReal.ofReal C' * eLpNorm u p mu := by
  classical
  have hp_ne_zero : p ≠ 0 := by
    intro hp0
    rw [hp0] at hp1
    exact absurd hp1 (by norm_num)
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hpt
  have hexp : (1 / p).toReal = 1 / p.toReal := by
    rw [one_div, ENNReal.toReal_inv, one_div]
  set b' : ℝ≥0∞ := max b 1 with hb'_def
  have hb'_le : b ≤ b' := le_max_left _ _
  have hb'_one : (1 : ℝ≥0∞) ≤ b' := le_max_right _ _
  have hb'_ne_top : b' ≠ ⊤ := by
    rw [hb'_def]
    exact (max_lt (lt_top_iff_ne_top.mpr hb) (by norm_num)).ne
  have hb'_toReal_pos : 0 < b'.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hb'_one)) hb'_ne_top
  set a' : ℝ≥0∞ := min a 1 with ha'_def
  have ha'_le : a' ≤ a := min_le_left _ _
  have ha'_one : a' ≤ 1 := min_le_right _ _
  have ha'_ne_zero : a' ≠ 0 := by
    rw [ha'_def]
    rcases le_or_gt a 1 with ha1 | ha1
    · simpa [min_eq_left ha1] using ha
    · simp [min_eq_right ha1.le]
  have ha'_ne_top : a' ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) ha'_one
  have ha'_toReal_pos : 0 < a'.toReal := ENNReal.toReal_pos ha'_ne_zero ha'_ne_top
  set C : ℝ := b'.toReal ^ (1 / p.toReal) with hC_def
  set C' : ℝ := (a'.toReal)⁻¹ ^ (1 / p.toReal) with hC'_def
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hb'_toReal_pos _
  have hC'_pos : 0 < C' := Real.rpow_pos_of_pos (inv_pos.mpr ha'_toReal_pos) _
  have hC_eq : ENNReal.ofReal C = ENNReal.ofReal b'.toReal ^ (1 / p).toReal := by
    rw [hC_def, hexp, ENNReal.ofReal_rpow_of_pos hb'_toReal_pos]
  have hC'_eq : ENNReal.ofReal C' =
      ((ENNReal.ofReal a'.toReal)⁻¹) ^ (1 / p).toReal := by
    rw [hC'_def, hexp]
    have h_inv : ENNReal.ofReal (a'.toReal)⁻¹ = (ENNReal.ofReal a'.toReal)⁻¹ :=
      ENNReal.ofReal_inv_of_pos ha'_toReal_pos
    rw [← h_inv, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ha'_toReal_pos)]
  refine ⟨C, C', hC_pos, hC'_pos, fun u => ?_⟩
  have hmap : eLpNorm u p mu = eLpNorm (u ∘ e.symm) p (nu.withDensity d) := by
    rw [hmu]
    exact e.symm.measurableEmbedding.eLpNorm_map_measure
  have hd_le_b' : ∀ᵐ y ∂nu, d y ≤ ENNReal.ofReal b'.toReal := by
    filter_upwards [hhi] with y hy
    rw [ENNReal.ofReal_toReal hb'_ne_top]
    exact hy.trans hb'_le
  have h_upper_measure : nu.withDensity d ≤ ENNReal.ofReal b'.toReal • nu := by
    calc
      nu.withDensity d ≤ nu.withDensity (fun _ : Y => ENNReal.ofReal b'.toReal) :=
        withDensity_mono hd_le_b'
      _ = ENNReal.ofReal b'.toReal • nu := withDensity_const _
  have h_upper :=
    eLpNorm_le_of_measure_le_smul (μ := nu) (μ' := nu.withDensity d)
      (c := ENNReal.ofReal b'.toReal) h_upper_measure
      (f := u ∘ e.symm) (p := p)
  have h_upper' :
      eLpNorm (u ∘ e.symm) p (nu.withDensity d) ≤
        ENNReal.ofReal C * eLpNorm (u ∘ e.symm) p nu := by
    calc
      eLpNorm (u ∘ e.symm) p (nu.withDensity d) ≤
          ENNReal.ofReal b'.toReal ^ (1 / p).toReal • eLpNorm (u ∘ e.symm) p nu := h_upper
      _ = ENNReal.ofReal C * eLpNorm (u ∘ e.symm) p nu := by
        rw [hC_eq, smul_eq_mul]
  have h_one_le : ∀ᵐ y ∂nu, (1 : ℝ≥0∞) ≤ (ENNReal.ofReal a'.toReal)⁻¹ * d y := by
    filter_upwards [hlo] with y hy
    have h_a' : ENNReal.ofReal a'.toReal = a' := ENNReal.ofReal_toReal ha'_ne_top
    rw [h_a']
    calc
      (1 : ℝ≥0∞) = a'⁻¹ * a' := (ENNReal.inv_mul_cancel ha'_ne_zero ha'_ne_top).symm
      _ ≤ a'⁻¹ * d y := by
        gcongr
        exact ha'_le.trans hy
  have h_lower_measure : nu ≤ (ENNReal.ofReal a'.toReal)⁻¹ • (nu.withDensity d) := by
    have h_smul_ne_top : (ENNReal.ofReal a'.toReal)⁻¹ ≠ ⊤ := by
      rw [ENNReal.ofReal_toReal ha'_ne_top]
      exact ENNReal.inv_ne_top.mpr ha'_ne_zero
    calc
      nu = nu.withDensity (fun _ : Y => (1 : ℝ≥0∞)) := by
        rw [show (fun _ : Y => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
      _ ≤ nu.withDensity (fun y : Y => (ENNReal.ofReal a'.toReal)⁻¹ * d y) :=
        withDensity_mono h_one_le
      _ = (ENNReal.ofReal a'.toReal)⁻¹ • (nu.withDensity d) := by
        have hfun : (fun y : Y => (ENNReal.ofReal a'.toReal)⁻¹ * d y) =
            ((ENNReal.ofReal a'.toReal)⁻¹ • d) := by
          funext y
          rw [Pi.smul_apply, smul_eq_mul]
        rw [hfun, withDensity_smul' _ _ h_smul_ne_top]
  have h_lower :=
    eLpNorm_le_of_measure_le_smul (μ := nu.withDensity d) (μ' := nu)
      (c := (ENNReal.ofReal a'.toReal)⁻¹) h_lower_measure
      (f := u ∘ e.symm) (p := p)
  have h_lower' :
      eLpNorm (u ∘ e.symm) p nu ≤ ENNReal.ofReal C' * eLpNorm u p mu := by
    calc
      eLpNorm (u ∘ e.symm) p nu ≤
          ((ENNReal.ofReal a'.toReal)⁻¹) ^ (1 / p).toReal •
            eLpNorm (u ∘ e.symm) p (nu.withDensity d) := h_lower
      _ = ENNReal.ofReal C' * eLpNorm u p mu := by
        rw [hC'_eq, hmap, smul_eq_mul]
  exact ⟨by rw [hmap]; exact h_upper', h_lower'⟩


theorem eLpNorm_le_const_mul_eLpNorm_of_map_density_bounds
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {mu : Measure X} {nu : Measure Y} (e : Y → X)
    {d : Y → ℝ≥0∞} {a b : ℝ≥0∞}
    (hmu : mu = Measure.map e (nu.withDensity d))
    (he : AEMeasurable e (nu.withDensity d))
    (ha : a ≠ 0) (hb : b ≠ ⊤)
    (hlo : ∀ᵐ y ∂nu, a ≤ d y) (hhi : ∀ᵐ y ∂nu, d y ≤ b)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ u : X → ℝ,
      AEStronglyMeasurable u mu →
      eLpNorm u p mu ≤ ENNReal.ofReal C * eLpNorm (u ∘ e) p nu ∧
      eLpNorm (u ∘ e) p nu ≤ ENNReal.ofReal C' * eLpNorm u p mu := by
  classical
  have hp_ne_zero : p ≠ 0 := by
    intro hp0
    rw [hp0] at hp1
    exact absurd hp1 (by norm_num)
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hpt
  have hexp : (1 / p).toReal = 1 / p.toReal := by
    rw [one_div, ENNReal.toReal_inv, one_div]
  set b' : ℝ≥0∞ := max b 1 with hb'_def
  have hb'_le : b ≤ b' := le_max_left _ _
  have hb'_one : (1 : ℝ≥0∞) ≤ b' := le_max_right _ _
  have hb'_ne_top : b' ≠ ⊤ := by
    rw [hb'_def]
    exact (max_lt (lt_top_iff_ne_top.mpr hb) (by norm_num)).ne
  have hb'_toReal_pos : 0 < b'.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hb'_one)) hb'_ne_top
  set a' : ℝ≥0∞ := min a 1 with ha'_def
  have ha'_le : a' ≤ a := min_le_left _ _
  have ha'_one : a' ≤ 1 := min_le_right _ _
  have ha'_ne_zero : a' ≠ 0 := by
    rw [ha'_def]
    rcases le_or_gt a 1 with ha1 | ha1
    · simpa [min_eq_left ha1] using ha
    · simp [min_eq_right ha1.le]
  have ha'_ne_top : a' ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) ha'_one
  have ha'_toReal_pos : 0 < a'.toReal := ENNReal.toReal_pos ha'_ne_zero ha'_ne_top
  set C : ℝ := b'.toReal ^ (1 / p.toReal) with hC_def
  set C' : ℝ := (a'.toReal)⁻¹ ^ (1 / p.toReal) with hC'_def
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hb'_toReal_pos _
  have hC'_pos : 0 < C' := Real.rpow_pos_of_pos (inv_pos.mpr ha'_toReal_pos) _
  have hC_eq : ENNReal.ofReal C = ENNReal.ofReal b'.toReal ^ (1 / p).toReal := by
    rw [hC_def, hexp, ENNReal.ofReal_rpow_of_pos hb'_toReal_pos]
  have hC'_eq : ENNReal.ofReal C' =
      ((ENNReal.ofReal a'.toReal)⁻¹) ^ (1 / p).toReal := by
    rw [hC'_def, hexp]
    have h_inv : ENNReal.ofReal (a'.toReal)⁻¹ = (ENNReal.ofReal a'.toReal)⁻¹ :=
      ENNReal.ofReal_inv_of_pos ha'_toReal_pos
    rw [← h_inv, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ha'_toReal_pos)]
  refine ⟨C, C', hC_pos, hC'_pos, fun u hu => ?_⟩
  have hmap : eLpNorm u p mu = eLpNorm (u ∘ e) p (nu.withDensity d) := by
    rw [hmu]
    exact eLpNorm_map_measure (by rwa [hmu] at hu) he
  have hd_le_b' : ∀ᵐ y ∂nu, d y ≤ ENNReal.ofReal b'.toReal := by
    filter_upwards [hhi] with y hy
    rw [ENNReal.ofReal_toReal hb'_ne_top]
    exact hy.trans hb'_le
  have h_upper_measure : nu.withDensity d ≤ ENNReal.ofReal b'.toReal • nu := by
    calc
      nu.withDensity d ≤ nu.withDensity (fun _ : Y => ENNReal.ofReal b'.toReal) :=
        withDensity_mono hd_le_b'
      _ = ENNReal.ofReal b'.toReal • nu := withDensity_const _
  have h_upper :=
    eLpNorm_le_of_measure_le_smul (μ := nu) (μ' := nu.withDensity d)
      (c := ENNReal.ofReal b'.toReal) h_upper_measure
      (f := u ∘ e) (p := p)
  have h_upper' :
      eLpNorm (u ∘ e) p (nu.withDensity d) ≤
        ENNReal.ofReal C * eLpNorm (u ∘ e) p nu := by
    calc
      eLpNorm (u ∘ e) p (nu.withDensity d) ≤
          ENNReal.ofReal b'.toReal ^ (1 / p).toReal • eLpNorm (u ∘ e) p nu := h_upper
      _ = ENNReal.ofReal C * eLpNorm (u ∘ e) p nu := by
        rw [hC_eq, smul_eq_mul]
  have h_one_le : ∀ᵐ y ∂nu, (1 : ℝ≥0∞) ≤ (ENNReal.ofReal a'.toReal)⁻¹ * d y := by
    filter_upwards [hlo] with y hy
    have h_a' : ENNReal.ofReal a'.toReal = a' := ENNReal.ofReal_toReal ha'_ne_top
    rw [h_a']
    calc
      (1 : ℝ≥0∞) = a'⁻¹ * a' := (ENNReal.inv_mul_cancel ha'_ne_zero ha'_ne_top).symm
      _ ≤ a'⁻¹ * d y := by
        gcongr
        exact ha'_le.trans hy
  have h_lower_measure : nu ≤ (ENNReal.ofReal a'.toReal)⁻¹ • (nu.withDensity d) := by
    have h_smul_ne_top : (ENNReal.ofReal a'.toReal)⁻¹ ≠ ⊤ := by
      rw [ENNReal.ofReal_toReal ha'_ne_top]
      exact ENNReal.inv_ne_top.mpr ha'_ne_zero
    calc
      nu = nu.withDensity (fun _ : Y => (1 : ℝ≥0∞)) := by
        rw [show (fun _ : Y => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
      _ ≤ nu.withDensity (fun y : Y => (ENNReal.ofReal a'.toReal)⁻¹ * d y) :=
        withDensity_mono h_one_le
      _ = (ENNReal.ofReal a'.toReal)⁻¹ • (nu.withDensity d) := by
        have hfun : (fun y : Y => (ENNReal.ofReal a'.toReal)⁻¹ * d y) =
            ((ENNReal.ofReal a'.toReal)⁻¹ • d) := by
          funext y
          rw [Pi.smul_apply, smul_eq_mul]
        rw [hfun, withDensity_smul' _ _ h_smul_ne_top]
  have h_lower :=
    eLpNorm_le_of_measure_le_smul (μ := nu.withDensity d) (μ' := nu)
      (c := (ENNReal.ofReal a'.toReal)⁻¹) h_lower_measure
      (f := u ∘ e) (p := p)
  have h_lower' :
      eLpNorm (u ∘ e) p nu ≤ ENNReal.ofReal C' * eLpNorm u p mu := by
    calc
      eLpNorm (u ∘ e) p nu ≤
          ((ENNReal.ofReal a'.toReal)⁻¹) ^ (1 / p).toReal •
            eLpNorm (u ∘ e) p (nu.withDensity d) := h_lower
      _ = ENNReal.ofReal C' * eLpNorm u p mu := by
        rw [hC'_eq, hmap, smul_eq_mul]
  exact ⟨by rw [hmap]; exact h_upper', h_lower'⟩

end Integration.Measure
end Analysis
end DifferentialGeometry
