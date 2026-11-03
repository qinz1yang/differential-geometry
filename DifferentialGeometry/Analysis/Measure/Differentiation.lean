module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal

namespace MeasureTheory

theorem ae_exists_ball_measure_le_mul_pow {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ρ σ : Measure V) [IsAddHaarMeasure ρ] [IsLocallyFiniteMeasure σ] :
    ∀ᵐ z ∂ρ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      σ (closedBall z r) ≤ ENNReal.ofReal (C * r ^ Module.finrank ℝ V) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv σ ρ, Measure.rnDeriv_lt_top σ ρ]
    with z hz hfin
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin.ne
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      σ (closedBall z r) / ρ (closedBall z r) < N :=
    hz.eventually (Iio_mem_nhds hN)
  refine ⟨(N : ℝ) * (ρ (ball (0 : V) 1)).toReal + 1, by positivity, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with r hr hrpos
  have hr0 : 0 < r := hrpos
  have hb : σ (closedBall z r) ≤ (N : ℝ≥0∞) * ρ (closedBall z r) :=
    ((ENNReal.div_lt_iff
      (Or.inl (measure_closedBall_pos ρ z hr0).ne')
      (Or.inl measure_closedBall_lt_top.ne)).mp hr).le
  have htop : ρ (ball (0 : V) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq0 : 0 ≤ r ^ Module.finrank ℝ V := pow_nonneg hr0.le _
  calc
    σ (closedBall z r) ≤ (N : ℝ≥0∞) * ρ (closedBall z r) := hb
    _ = (N : ℝ≥0∞) * (ENNReal.ofReal (r ^ Module.finrank ℝ V) * ρ (ball (0 : V) 1)) := by
      rw [addHaar_closedBall ρ z hr0.le]
    _ = ENNReal.ofReal ((N : ℝ) * r ^ Module.finrank ℝ V *
          (ρ (ball (0 : V) 1)).toReal) := by
      rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul hN0,
        ENNReal.ofReal_mul (mul_nonneg hN0 hq0), ENNReal.ofReal_toReal htop]
    _ ≤ ENNReal.ofReal (((N : ℝ) * (ρ (ball (0 : V) 1)).toReal + 1) *
          r ^ Module.finrank ℝ V) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith

end MeasureTheory
