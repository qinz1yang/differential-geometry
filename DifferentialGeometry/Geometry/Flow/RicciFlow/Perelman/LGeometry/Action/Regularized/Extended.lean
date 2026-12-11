module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import DifferentialGeometry.Analysis.Integration.Integral.LowerBounded
public import DifferentialGeometry.Analysis.Integration.Integral.QuadraticComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open MeasureTheory Set
open DifferentialGeometry.Analysis
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {D : TimeInterval.RealTimeInterval}

private theorem scalar_floor_le_lRegularizedLagrangian
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T B a b : ℝ) (α : ℝ → M)
    (hscalar : ∀ᵐ s ∂volume.restrict (Ioo a b), -B ≤ S.scalar (T - s ^ 2) (α s)) :
    (fun s ↦ -2 * B * s ^ 2) ≤ᵐ[volume.restrict (Ioo a b)]
      lRegularizedLagrangian S T α := by
  filter_upwards [hscalar] with s hs
  have hkin := DifferentialGeometry.metric_inner_self_nonneg (S.metric (T - s ^ 2)) (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α s)
  have hscalar' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * s ^ 2 by positivity)
  dsimp only [lRegularizedLagrangian]
  nlinarith

def lRegularizedExtendedAction
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T B : ℝ) (α : ℝ → M) (a b : ℝ) : WithTop ℝ :=
  lowerBoundedIntegral (lRegularizedLagrangian S T α) (fun s ↦ -2 * B * s ^ 2)
    (volume.restrict (Ioo a b))

theorem lRegularizedExtendedAction_eq_action
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T B : ℝ) (α : ℝ → M) {a b : ℝ}
    (hab : a ≤ b) (hα : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b)
    (hscalar : ∀ᵐ s ∂volume.restrict (Ioo a b), -B ≤ S.scalar (T - s ^ 2) (α s)) :
    lRegularizedExtendedAction S T B α a b = (lRegularizedAction S T α a b : WithTop ℝ) := by
  have hquadB : Integrable (fun s : ℝ ↦ -2 * B * s ^ 2) (volume.restrict (Ioo a b)) :=
    (continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [lRegularizedExtendedAction, lowerBoundedIntegral_eq_integral
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hα)
    hquadB (scalar_floor_le_lRegularizedLagrangian S T B a b α hscalar)]
  rw [lRegularizedAction, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

theorem lRegularizedExtendedAction_eq_top_iff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T B : ℝ) (α : ℝ → M) {a b : ℝ}
    (hab : a ≤ b)
    (hα : AEStronglyMeasurable (lRegularizedLagrangian S T α) (volume.restrict (Ioo a b)))
    (hscalar : ∀ᵐ s ∂volume.restrict (Ioo a b), -B ≤ S.scalar (T - s ^ 2) (α s)) :
    lRegularizedExtendedAction S T B α a b = ⊤ ↔
      ¬ IntervalIntegrable (lRegularizedLagrangian S T α) volume a b := by
  have hquadB : Integrable (fun s : ℝ ↦ -2 * B * s ^ 2) (volume.restrict (Ioo a b)) :=
    (continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [lRegularizedExtendedAction, lowerBoundedIntegral_eq_top_iff hα
    hquadB (scalar_floor_le_lRegularizedLagrangian S T B a b α hscalar)]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  rfl

theorem lRegularizedExtendedAction_congr_scalar_lower_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T B C : ℝ) (α : ℝ → M) (a b : ℝ)
    (hα : AEStronglyMeasurable (lRegularizedLagrangian S T α) (volume.restrict (Ioo a b)))
    (hB : ∀ᵐ s ∂volume.restrict (Ioo a b), -B ≤ S.scalar (T - s ^ 2) (α s))
    (hC : ∀ᵐ s ∂volume.restrict (Ioo a b), -C ≤ S.scalar (T - s ^ 2) (α s)) :
    lRegularizedExtendedAction S T B α a b = lRegularizedExtendedAction S T C α a b := by
  have hquadB : Integrable (fun s : ℝ ↦ -2 * B * s ^ 2) (volume.restrict (Ioo a b)) :=
    (continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hquadC : Integrable (fun s : ℝ ↦ -2 * C * s ^ 2) (volume.restrict (Ioo a b)) :=
    (continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact lowerBoundedIntegral_congr_lower_bound hα
    hquadB hquadC
    (scalar_floor_le_lRegularizedLagrangian S T B a b α hB)
    (scalar_floor_le_lRegularizedLagrangian S T C a b α hC)

theorem lRegularizedExtendedAction_eq_lintegral
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T B : ℝ) (α : ℝ → M) {a b : ℝ} (hab : a ≤ b) :
    lRegularizedExtendedAction S T B α a b =
      if (∫⁻ s in Ioo a b, ENNReal.ofReal (lRegularizedLagrangian S T α s + 2 * B * s ^ 2)) = (⊤ : ℝ≥0∞) then ⊤ else
        ↑((∫⁻ s in Ioo a b, ENNReal.ofReal (lRegularizedLagrangian S T α s + 2 * B * s ^ 2)).toReal -
          2 * B / 3 * (b ^ 3 - a ^ 3) : ℝ) := by
  have hint : ∫ s in Ioo a b, -2 * B * s ^ 2 = -(2 * B / 3 * (b ^ 3 - a ^ 3)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  unfold lRegularizedExtendedAction lowerBoundedIntegral
  rw [hint]
  simp only [neg_mul, neg_neg, sub_eq_add_neg]

theorem lRegularizedExtendedAction_add
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T B : ℝ) (α : ℝ → M) {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hα : AEStronglyMeasurable (lRegularizedLagrangian S T α) (volume.restrict (Ioo a b)))
    (hscalar : ∀ᵐ s ∂volume.restrict (Ioo a b), -B ≤ S.scalar (T - s ^ 2) (α s)) :
    lRegularizedExtendedAction S T B α a b =
      lRegularizedExtendedAction S T B α a c + lRegularizedExtendedAction S T B α c b := by
  have hquadB : Integrable (fun s : ℝ ↦ -2 * B * s ^ 2) (volume.restrict (Ioo a b)) :=
    (continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold lRegularizedExtendedAction
  exact lowerBoundedIntegral_Ioo_add hac hcb hα hquadB
    (scalar_floor_le_lRegularizedLagrangian S T B a b α hscalar)

end DifferentialGeometry.RicciFlow.Perelman
