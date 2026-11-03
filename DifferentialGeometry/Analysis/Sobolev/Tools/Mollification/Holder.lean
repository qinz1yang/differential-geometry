module

public import Mathlib.Topology.MetricSpace.Holder
public import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Basic
public import DifferentialGeometry.Analysis.Sobolev.Mollification.Holder
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Convolution NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

private theorem integrable_mollifier_mul {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => mollifierEps hε y * f (x - y)) volume := by
  exact ((mollifierEps_continuous hε).mul
    (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((mollifierEps_compactSupport hε).mul_right)


theorem le_mollifyEps_of_le {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, c ≤ f x) (x : EuclideanSpace ℝ (Fin d)) :
    c ≤ mollifyEps hε f x := by
  calc
    c = ∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y * c := by
      rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]
    _ ≤ mollifyEps hε f x := by
      rw [mollifyEps_apply]
      exact integral_mono ((mollifierEps_integrable hε).mul_const c)
        (integrable_mollifier_mul hε hf x) (fun y =>
          mul_le_mul_of_nonneg_left (hc _) (mollifierEps_nonneg hε y))

theorem mollifyEps_le_of_le {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, f x ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    mollifyEps hε f x ≤ c := by
  calc
    mollifyEps hε f x ≤ ∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y * c := by
      rw [mollifyEps_apply]
      exact integral_mono (integrable_mollifier_mul hε hf x)
        ((mollifierEps_integrable hε).mul_const c) (fun y =>
          mul_le_mul_of_nonneg_left (hc _) (mollifierEps_nonneg hε y))
    _ = c := by rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]

theorem holderWith_mollifyEps {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K α : ℝ≥0}
    (hα : 0 < α) (hf : HolderWith K α f) :
    HolderWith K α (mollifyEps hε f) := by
  simpa only [mollifyEps] using
    holderWith_convolution_le_of_integral_eq_one (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (mollifierEps_continuous hε) (mollifierEps_compactSupport hε)
      (mollifierEps_nonneg hε) (mollifierEps_integral_eq_one hε) hα hf

theorem norm_mollifyEps_sub_le_of_holderWith {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K α : ℝ≥0}
    (hα : 0 < α) (hf : HolderWith K α f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖mollifyEps hε f x - f x‖ ≤ (K : ℝ) * ε ^ (α : ℝ) := by
  simpa only [mollifyEps] using
    norm_convolution_sub_le_of_holderWith (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (mollifierEps_continuous hε) (mollifierEps_compactSupport hε)
      (mollifierEps_nonneg hε) (mollifierEps_integral_eq_one hε) hα hf hε
      (mollifierEps_tsupport_subset_closedBall_eps hε) x

end DifferentialGeometry.Analysis.Sobolev
