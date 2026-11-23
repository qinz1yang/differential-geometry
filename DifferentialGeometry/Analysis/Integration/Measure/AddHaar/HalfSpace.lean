module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Measure

theorem addHaar_halfSpace_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (a : ℝ) :
    μ {x | ℓ x ≤ a} = ⊤ := by
  obtain ⟨u, hu⟩ : ∃ u : E, ℓ u ≠ 0 := by
    by_contra h
    apply hℓ
    ext x
    exact not_not.mp (not_exists.mp h x)
  let v : E := (ℓ u)⁻¹ • u
  have hv : ℓ v = 1 := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  have hnt : Nontrivial E := by
    by_contra h
    have : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    exact hℓ (Subsingleton.elim ℓ 0)
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos_iff.mpr hnt
  let C : ℝ := ‖ℓ‖ + 1
  have hC : 0 < C := by positivity
  let r : ℕ → ℝ := fun n => (n : ℝ) / C
  let c : ℕ → E := fun n => (a - n) • v
  have hr_nonneg (n : ℕ) : 0 ≤ r n := by positivity
  have hmul (n : ℕ) : ‖ℓ‖ * r n ≤ (n : ℝ) := by
    have hle : ‖ℓ‖ / C ≤ 1 := by
      rw [div_le_one hC]
      dsimp only [C]
      linarith [norm_nonneg ℓ]
    calc
      ‖ℓ‖ * r n = (‖ℓ‖ / C) * (n : ℝ) := by
        dsimp only [r]
        ring
      _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  have hball (n : ℕ) : closedBall (c n) (r n) ⊆ {x | ℓ x ≤ a} := by
    intro x hx
    have hdist : ‖x - c n‖ ≤ r n := by
      simpa only [dist_eq_norm, norm_sub_rev] using mem_closedBall_iff_norm.mp hx
    have hxle : ℓ x - (a - (n : ℝ)) ≤ (n : ℝ) := by
      calc
        ℓ x - (a - (n : ℝ)) = ℓ (x - c n) := by
          simp only [c, map_sub, map_smul, hv, smul_eq_mul, mul_one]
        _ ≤ |ℓ (x - c n)| := le_abs_self _
        _ ≤ ‖ℓ‖ * ‖x - c n‖ := by
          simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (x - c n)
        _ ≤ ‖ℓ‖ * r n := mul_le_mul_of_nonneg_left hdist (norm_nonneg ℓ)
        _ ≤ (n : ℝ) := hmul n
    calc
      ℓ x = (ℓ x - (a - (n : ℝ))) + (a - (n : ℝ)) := by ring
      _ ≤ (n : ℝ) + (a - (n : ℝ)) := by
        simpa only [add_comm] using add_le_add_left hxle (a - (n : ℝ))
      _ = a := by ring
  have hrn : Tendsto r atTop atTop := by
    exact tendsto_natCast_atTop_atTop.atTop_div_const hC
  have hpow : Tendsto (fun n : ℕ => (r n) ^ Module.finrank ℝ E) atTop atTop :=
    (Filter.tendsto_pow_atTop hd.ne').comp hrn
  have hpow' : Tendsto (fun n : ℕ => ENNReal.ofReal ((r n) ^ Module.finrank ℝ E))
      atTop (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp hpow
  have hpos : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hlim : Tendsto (fun n : ℕ => μ (closedBall (c n) (r n))) atTop (𝓝 ⊤) := by
    have h := ENNReal.Tendsto.mul_const (b := μ (ball (0 : E) 1)) hpow'
      (Or.inl ENNReal.top_ne_zero)
    rw [ENNReal.top_mul hpos] at h
    refine h.congr fun n => ?_
    rw [Measure.addHaar_closedBall μ _ (hr_nonneg n)]
  exact top_unique (le_of_tendsto' hlim fun n => measure_mono (hball n))

end Measure

section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

private theorem euclideanSpace_proj_two_ne_zero :
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≠ 0 := by
  intro h
  have hz := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => f (EuclideanSpace.single 2 1)) h
  simp [EuclideanSpace.proj] at hz

theorem addHaar_lowerHalfSpace_eq_top [MeasurableSpace (EuclideanSpace ℝ (Fin 3))]
    [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure] :
    μ {p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ 0} = ⊤ := by
  simpa using
    Measure.addHaar_halfSpace_eq_top μ (EuclideanSpace.proj (2 : Fin 3))
      euclideanSpace_proj_two_ne_zero 0

end DifferentialGeometry.Analysis

end
