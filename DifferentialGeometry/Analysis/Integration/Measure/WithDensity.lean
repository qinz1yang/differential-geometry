module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem integral_eq_integral_withDensity_of_eq_mul_add
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    {ν : Measure Y} {e : X → Y} (he : MeasurableEmbedding e)
    {J0 J T : X → ℝ} {d2 : Y → ℝ} {μ : Measure X}
    (hμ : μ = (Measure.comap e ν).withDensity (fun x => ENNReal.ofReal (J0 x)))
    (hacc : Integrable T μ ∧ ∫ x, T x ∂μ = 0)
    (hpoint : ∀ x, d2 (e x) = J0 x * (J x + T x))
    (hJ0 : Continuous J0) (hJ0nonneg : ∀ x, 0 ≤ J0 x)
    (hd2 : IntegrableOn d2 (Set.range e) ν) :
    Integrable J μ ∧ ∫ y in Set.range e, d2 y ∂ν = ∫ x, J x ∂μ := by
  have hJ0m : Measurable (fun x => ENNReal.ofReal (J0 x)) :=
    ENNReal.measurable_ofReal.comp hJ0.measurable
  have hJ0finite : ∀ᵐ x ∂Measure.comap e ν, ENNReal.ofReal (J0 x) < (⊤ : ENNReal) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hJ0real (x : X) : (ENNReal.ofReal (J0 x)).toReal = J0 x :=
    ENNReal.toReal_ofReal (hJ0nonneg x)
  have hd2D : Integrable (fun x => d2 (e x)) (Measure.comap e ν) := by
    have hm := he.integrable_map_iff (μ := Measure.comap e ν) (g := d2)
    rw [he.map_comap] at hm
    exact hm.mp hd2
  have hweighted : Integrable (fun x => J0 x * (J x + T x)) (Measure.comap e ν) :=
    hd2D.congr (Eventually.of_forall hpoint)
  have hsum : Integrable (fun x => J x + T x) μ := by
    rw [hμ]
    apply (integrable_withDensity_iff_integrable_smul' hJ0m hJ0finite).mpr
    simpa only [hJ0real, smul_eq_mul] using hweighted
  have hJint : Integrable J μ := by
    exact (hsum.sub hacc.1).congr (Eventually.of_forall fun x =>
      add_sub_cancel_right (J x) (T x))
  have hvolIntegral : (∫ x, J x + T x ∂μ) =
      ∫ x, J0 x * (J x + T x) ∂Measure.comap e ν := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hJ0m hJ0finite]
    simp only [hJ0real, smul_eq_mul]
  have hmap : (∫ x, d2 (e x) ∂Measure.comap e ν) =
      ∫ y in Set.range e, d2 y ∂ν := by
    have h := he.integral_map (μ := Measure.comap e ν) d2
    rw [he.map_comap] at h
    exact h.symm
  refine ⟨hJint, ?_⟩
  calc
    (∫ y in Set.range e, d2 y ∂ν) = ∫ x, d2 (e x) ∂Measure.comap e ν := hmap.symm
    _ = ∫ x, J0 x * (J x + T x) ∂Measure.comap e ν :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∫ x, J x + T x ∂μ := hvolIntegral.symm
    _ = ∫ x, J x ∂μ := by rw [integral_add hJint hacc.1, hacc.2, add_zero]

namespace Integration

theorem exists_restrict_le_smul_withDensity
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {mu : Measure X} {U : Set X} (hU : IsOpen U) {rho : X → ℝ}
    (hrho : ContinuousOn rho U) (hpos : ∀ x ∈ U, 0 < rho x)
    {K : Set X} (hK : IsCompact K) (hK_meas : MeasurableSet K) (hKU : K ⊆ U) :
    ∃ c > 0, mu.restrict K ≤ ENNReal.ofReal c •
      (mu.withDensity (fun x => ENNReal.ofReal (rho x))).restrict U := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨1, by norm_num, ?_⟩
    rw [hK_empty, Measure.restrict_empty]
    exact Measure.zero_le _
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨x_min, hx_min, h_min⟩ := hK.exists_isMinOn hK_ne (hrho.mono hKU)
  have hxpos : 0 < rho x_min := hpos x_min (hKU hx_min)
  refine ⟨1 / rho x_min, by positivity, ?_⟩
  refine Measure.le_iff.2 ?_
  intro A hA
  rw [Measure.restrict_apply hA]
  rw [Measure.smul_apply, Measure.restrict_apply hA]
  rw [withDensity_apply _ (hA.inter hU.measurableSet)]
  have h_subset : A ∩ K ⊆ A ∩ U := Set.inter_subset_inter_right A hKU
  have h_setmono : (∫⁻ x in A ∩ K, ENNReal.ofReal (rho x) ∂mu) ≤
      ∫⁻ x in A ∩ U, ENNReal.ofReal (rho x) ∂mu :=
    MeasureTheory.lintegral_mono_set h_subset
  have h_pointwise : (∫⁻ x in A ∩ K, ENNReal.ofReal (rho x_min) ∂mu) ≤
      ∫⁻ x in A ∩ K, ENNReal.ofReal (rho x) ∂mu := by
    apply MeasureTheory.setLIntegral_mono'
    · exact hA.inter hK_meas
    · intro x hx
      exact ENNReal.ofReal_le_ofReal (h_min hx.2)
  have h_const : (∫⁻ _x in A ∩ K, ENNReal.ofReal (rho x_min) ∂mu) =
      ENNReal.ofReal (rho x_min) * mu (A ∩ K) := by
    rw [MeasureTheory.setLIntegral_const]
  have h_step1 : mu (A ∩ K) = ENNReal.ofReal (1 / rho x_min) *
      (ENNReal.ofReal (rho x_min) * mu (A ∩ K)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    rw [show (1 / rho x_min) * rho x_min = 1 from by field_simp]
    rw [_root_.ENNReal.ofReal_one, one_mul]
  rw [h_step1]
  rw [smul_eq_mul]
  gcongr
  exact le_trans (le_of_eq h_const.symm) (h_pointwise.trans h_setmono)

end Integration

end DifferentialGeometry.Analysis
