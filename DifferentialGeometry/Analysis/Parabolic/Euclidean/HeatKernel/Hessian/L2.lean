module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

section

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

end

end

noncomputable section

open Complex MeasureTheory Real
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def heatHessSym (v w : V) (z : WithLp 2 (ℝ × V)) : ℂ :=
  -((2 * π * inner ℝ v z.snd * inner ℝ w z.snd : ℝ) : ℂ) /
    (((2 * π * ‖z.snd‖ ^ 2 : ℝ) : ℂ) + I * (z.fst : ℂ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem heatHessSym_norm (v w : V) (z : WithLp 2 (ℝ × V)) :
    ‖heatHessSym v w z‖ ≤ ‖v‖ * ‖w‖ := by
  by_cases hz : z.snd = 0
  · simp [heatHessSym, hz, mul_nonneg]
  let k : ℝ := 2 * π
  let d : ℂ := ((k * ‖z.snd‖ ^ 2 : ℝ) : ℂ) + I * (z.fst : ℂ)
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hzn : 0 < ‖z.snd‖ := norm_pos_iff.mpr hz
  have hd_re : d.re = k * ‖z.snd‖ ^ 2 := by
    change (↑(k * ‖z.snd‖ ^ 2) + I * ↑z.fst : ℂ).re = _
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, I_re, zero_mul,
      I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero]
  have hd_lower : k * ‖z.snd‖ ^ 2 ≤ ‖d‖ := by
    rw [← hd_re]
    exact re_le_norm d
  have hd_pos : 0 < ‖d‖ :=
    lt_of_lt_of_le (mul_pos hk (sq_pos_of_pos hzn)) hd_lower
  have hv := norm_inner_le_norm (𝕜 := ℝ) v z.snd
  have hw := norm_inner_le_norm (𝕜 := ℝ) w z.snd
  have hv' : |inner ℝ v z.snd| ≤ ‖v‖ * ‖z.snd‖ := by
    simpa only [Real.norm_eq_abs] using hv
  have hw' : |inner ℝ w z.snd| ≤ ‖w‖ * ‖z.snd‖ := by
    simpa only [Real.norm_eq_abs] using hw
  change ‖-((k * inner ℝ v z.snd * inner ℝ w z.snd : ℝ) : ℂ) /
    d‖ ≤ ‖v‖ * ‖w‖
  rw [norm_div]
  apply (div_le_iff₀ hd_pos).2
  calc
    ‖-((k * inner ℝ v z.snd * inner ℝ w z.snd : ℝ) : ℂ)‖
        = k * |inner ℝ v z.snd| * |inner ℝ w z.snd| := by
            simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hk]
    _ ≤ k * (‖v‖ * ‖z.snd‖) * (‖w‖ * ‖z.snd‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv' hk.le) hw' (abs_nonneg _)
        (mul_nonneg hk.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = (‖v‖ * ‖w‖) * (k * ‖z.snd‖ ^ 2) := by ring
    _ ≤ (‖v‖ * ‖w‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_left hd_lower (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem heatHessSym_meas (v w : V) : Measurable (heatHessSym v w) := by
  unfold heatHessSym
  fun_prop

theorem heatHessSym_memLp (v w : V) :
    MemLp (heatHessSym v w) ⊤ (volume : Measure (WithLp 2 (ℝ × V))) :=
  memLp_top_of_bound (heatHessSym_meas v w).aestronglyMeasurable
    (‖v‖ * ‖w‖) (Filter.Eventually.of_forall (heatHessSym_norm v w))

def heatHessFreq (v w : V)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V))) :=
  let hmem : MemLp (fun z => heatHessSym v w z * f z) 2
      (volume : Measure (WithLp 2 (ℝ × V))) := by
    change MemLp (heatHessSym v w * (f : WithLp 2 (ℝ × V) → ℂ)) 2
      (volume : Measure (WithLp 2 (ℝ × V)))
    exact (heatHessSym_memLp v w).smul (Lp.memLp f)
  hmem.toLp (fun z => heatHessSym v w z * f z)

theorem heatHessFreq_ae (v w : V)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    heatHessFreq v w f =ᵐ[volume] fun z => heatHessSym v w z * f z := by
  unfold heatHessFreq
  apply MemLp.coeFn_toLp

private theorem heatHessFreq_eq_mulLp (v w : V)
    (g : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    heatHessFreq v w g =
      DifferentialGeometry.Analysis.mulLp (heatHessSym v w) (heatHessSym_meas v w)
        (M := ‖v‖ * ‖w‖) (heatHessSym_norm v w) g :=
  Lp.ext ((heatHessFreq_ae v w g).trans
    (DifferentialGeometry.Analysis.mulLp_ae (heatHessSym v w) (heatHessSym_meas v w)
      (M := ‖v‖ * ‖w‖) (heatHessSym_norm v w) g).symm)

theorem heatHessFreq_norm (v w : V)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    ‖heatHessFreq v w f‖ ≤ (‖v‖ * ‖w‖) * ‖f‖ := by
  rw [heatHessFreq_eq_mulLp]
  exact DifferentialGeometry.Analysis.norm_mulLp_le _ _ _ _

def heatHessL2 (v w : V)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V))) :=
  (Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × V)) ℂ).symm
    (heatHessFreq v w (Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × V)) ℂ f))

private theorem heatHessL2_eq_fourierMultiplier (v w : V)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    heatHessL2 v w f =
      DifferentialGeometry.Analysis.fourierMultiplier (heatHessSym v w) (heatHessSym_meas v w)
        (M := ‖v‖ * ‖w‖) (heatHessSym_norm v w) f := by
  rw [heatHessL2, DifferentialGeometry.Analysis.fourierMultiplier, heatHessFreq_eq_mulLp]

theorem heatHessL2_fourier (v w : V)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × V)) ℂ (heatHessL2 v w f) =
      heatHessFreq v w (Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × V)) ℂ f) := by
  rw [heatHessL2_eq_fourierMultiplier, DifferentialGeometry.Analysis.fourierMultiplier,
    LinearIsometryEquiv.apply_symm_apply]
  exact (heatHessFreq_eq_mulLp v w _).symm

theorem heatHessL2_norm (v w : V)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V)))) :
    ‖heatHessL2 v w f‖ ≤ (‖v‖ * ‖w‖) * ‖f‖ := by
  rw [heatHessL2_eq_fourierMultiplier]
  exact DifferentialGeometry.Analysis.norm_fourierMultiplier_le _ _ _ _

end DifferentialGeometry.Analysis.Parabolic.Euclidean
