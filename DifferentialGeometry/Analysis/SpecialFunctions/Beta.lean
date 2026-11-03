module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace DifferentialGeometry
namespace Analysis
namespace SpecialFunctions

theorem integral_betaKernel {a b t : ℝ} (ht : 0 < t) :
    ∫ s : ℝ in (0 : ℝ)..t, (t - s) ^ (a - 1) * s ^ (b - 1) =
      t ^ (a + b - 1) * (Complex.betaIntegral (b : ℂ) (a : ℂ)).re := by
  have hcomplex :
      (∫ s : ℝ in (0 : ℝ)..t,
        ((t - s : ℝ) : ℂ) ^ ((a : ℂ) - 1) * (s : ℂ) ^ ((b : ℂ) - 1)) =
        (t : ℂ) ^ ((b : ℂ) + (a : ℂ) - 1) *
          Complex.betaIntegral (b : ℂ) (a : ℂ) := by
    simpa [Complex.ofReal_sub, mul_comm, add_comm] using
      (Complex.betaIntegral_scaled (b : ℂ) (a : ℂ) ht)
  have hcoerce :
      ((∫ s : ℝ in (0 : ℝ)..t, (t - s) ^ (a - 1) * s ^ (b - 1) : ℝ) : ℂ) =
        ∫ s : ℝ in (0 : ℝ)..t,
          ((t - s : ℝ) : ℂ) ^ ((a : ℂ) - 1) * (s : ℂ) ^ ((b : ℂ) - 1) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    beta_reduce
    rw [Complex.ofReal_mul]
    rw [show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by
      push_cast
      ring]
    rw [show ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) by
      push_cast
      ring]
    rw [← Complex.ofReal_cpow (sub_nonneg.mpr hs.2) (a - 1),
      ← Complex.ofReal_cpow hs.1 (b - 1)]
  have hre := congrArg Complex.re (hcoerce.trans hcomplex)
  have htpow : (t : ℂ) ^ ((b : ℂ) + (a : ℂ) - 1) =
      ((t ^ (a + b - 1) : ℝ) : ℂ) := by
    have hexp : (b : ℂ) + (a : ℂ) - 1 = ((a + b - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, ← Complex.ofReal_cpow ht.le]
  rw [htpow] at hre
  simpa using hre

end SpecialFunctions
end Analysis
end DifferentialGeometry

end
