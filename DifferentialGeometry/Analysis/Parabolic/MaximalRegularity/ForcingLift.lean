module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {T : ℝ}
  {XH XL YH YL ZH ZL : Type*}
  [NormedAddCommGroup XH] [NormedSpace ℝ XH]
  [NormedAddCommGroup XL] [NormedSpace ℝ XL]
  [NormedAddCommGroup YH] [NormedSpace ℝ YH]
  [NormedAddCommGroup YL] [NormedSpace ℝ YL]

theorem exists_forcing_lift
    (J : XH →L[ℝ] XL) (K : YH →L[ℝ] YL)
    (Lh : YH →L[ℝ] XH) (Ll : YL →L[ℝ] XL)
    (Qh : YH →L[ℝ] XH) (Ql : YL →L[ℝ] XL)
    (mh : ZH → XH → XH) (ml : ZL → XL → XL)
    (aH : ℝ → ZH) (aL : ℝ → ZL) (f0 : YH) (U : timeL2 YH T)
    (F : timeL2 XL T) (b : timeL2 XH T)
    (hL : ∀ x, J (Lh x) = Ll (K x))
    (hQ : ∀ x, J (Qh x) = Ql (K x))
    (hM : ∀ t x, J (mh (aH t) x) = ml (aL t) (J x))
    (hlow : ∀ᵐ t ∂(timeMeasure T),
      Ll (K (U t)) + F t = ml (aL t) (Ql (K (f0 + U t))) + J (b t))
    (hmem : MemLp (fun t => mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t))
      2 (timeMeasure T)) :
    ∃ FH : timeL2 XH T,
      J.compLpL 2 (timeMeasure T) FH = F ∧
      ∀ᵐ t ∂(timeMeasure T),
        Lh (U t) + FH t = mh (aH t) (Qh (f0 + U t)) + b t := by
  let H : ℝ → XH := fun t => mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t)
  let FH := hmem.toLp H
  have hFH : ∀ᵐ t ∂(timeMeasure T), FH t = H t := hmem.coeFn_toLp
  refine ⟨FH, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [J.coeFn_compLpL (p := 2) (μ := timeMeasure T) FH,
      hFH, hlow] with t hj hf hl
    rw [hj, hf]
    change J (mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t)) = F t
    rw [map_sub, map_add, hM, hQ, hL]
    exact (eq_sub_of_add_eq' hl).symm
  · filter_upwards [hFH] with t ht
    rw [ht]
    change Lh (U t) + (mh (aH t) (Qh (f0 + U t)) + b t - Lh (U t)) = _
    abel

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
