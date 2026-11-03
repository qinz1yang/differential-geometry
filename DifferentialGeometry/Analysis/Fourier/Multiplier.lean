module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem memLp_mul_of_bound (m : E → ℂ) (hm : Measurable m) {M : ℝ}
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ => m ξ * g ξ) 2 (volume : Measure E) :=
  MemLp.of_le_mul (Lp.memLp g) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun ξ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _))

def mulLp (m : E → ℂ) (hm : Measurable m) {M : ℝ} (hM : ∀ ξ, ‖m ξ‖ ≤ M)
    (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (memLp_mul_of_bound m hm hM g).toLp (fun ξ => m ξ * g ξ)

theorem mulLp_ae (m : E → ℂ) (hm : Measurable m) {M : ℝ}
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (g : Lp ℂ 2 (volume : Measure E)) :
    mulLp m hm hM g =ᵐ[volume] fun ξ => m ξ * g ξ := by
  unfold mulLp
  exact MemLp.coeFn_toLp _

theorem norm_mulLp_le (m : E → ℂ) (hm : Measurable m) {M : ℝ}
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (g : Lp ℂ 2 (volume : Measure E)) :
    ‖mulLp m hm hM g‖ ≤ M * ‖g‖ := by
  unfold mulLp
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bound m hm hM g)] with ξ hξ
  rw [hξ, norm_mul]
  exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)

def fourierMultiplier (m : E → ℂ) (hm : Measurable m) {M : ℝ}
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E ℂ).symm (mulLp m hm hM (Lp.fourierTransformₗᵢ E ℂ f))

theorem fourierMultiplier_fourier (m : E → ℂ) (hm : Measurable m) {M : ℝ}
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.fourierTransformₗᵢ E ℂ (fourierMultiplier m hm hM f) =
      (memLp_mul_of_bound m hm hM (Lp.fourierTransformₗᵢ E ℂ f)).toLp
        (fun ξ => m ξ * Lp.fourierTransformₗᵢ E ℂ f ξ) := by
  unfold fourierMultiplier mulLp
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem norm_fourierMultiplier_le (m : E → ℂ) (hm : Measurable m) {M : ℝ}
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (f : Lp ℂ 2 (volume : Measure E)) :
    ‖fourierMultiplier m hm hM f‖ ≤ M * ‖f‖ := by
  unfold fourierMultiplier
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖mulLp m hm hM (Lp.fourierTransformₗᵢ E ℂ f)‖ ≤
        M * ‖Lp.fourierTransformₗᵢ E ℂ f‖ := norm_mulLp_le m hm hM _
    _ = M * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

end DifferentialGeometry.Analysis
