module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Integration

theorem integral_norm_le_card_mul_of_finite_ball_cover
    {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {K : X → ℝ} {f : X → F} {S : Set X} {s : Finset X} {R D : ℝ}
    (hSm : MeasurableSet S) (hS : S ⊆ ⋃ c ∈ s, Metric.ball c R)
    (hD : 0 ≤ D)
    (hpiece : ∀ c ∈ s, ∫ x in S ∩ Metric.ball c R, ‖K x • f x‖ ∂μ ≤ D) :
    ∫ x in S, ‖K x • f x‖ ∂μ ≤ s.card * D := by
  let g : X → ℝ := fun x => ‖K x • f x‖
  by_cases hInt : IntegrableOn g S μ
  · have hsummand_int : ∀ c ∈ s,
        Integrable (fun x => (S ∩ Metric.ball c R).indicator g x) μ := by
      intro c hc
      exact (hInt.mono_set Set.inter_subset_left).integrable_indicator
        (hSm.inter Metric.isOpen_ball.measurableSet)
    have hsumint : Integrable
        (fun x => ∑ c ∈ s, (S ∩ Metric.ball c R).indicator g x) μ :=
      integrable_finsetSum s hsummand_int
    have hle : (fun x => S.indicator g x) ≤
        fun x => ∑ c ∈ s, (S ∩ Metric.ball c R).indicator g x := by
      intro x
      change S.indicator g x ≤ ∑ c ∈ s, (S ∩ Metric.ball c R).indicator g x
      by_cases hx : x ∈ S
      · have hcover : x ∈ ⋃ c ∈ s, Metric.ball c R := hS hx
        simp only [Set.mem_iUnion, exists_prop] at hcover
        rcases hcover with ⟨c, hcs, hcb⟩
        calc
          S.indicator g x = g x := Set.indicator_of_mem hx _
          _ = (S ∩ Metric.ball c R).indicator g x := by
            rw [Set.indicator_of_mem (Set.mem_inter hx hcb)]
          _ ≤ ∑ d ∈ s, (S ∩ Metric.ball d R).indicator g x := by
            exact Finset.single_le_sum
              (fun d hd => Set.indicator_nonneg (f := g)
                (s := S ∩ Metric.ball d R) (fun _ _ => norm_nonneg _) x) hcs
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg
          (fun d hd => Set.indicator_nonneg (f := g)
            (s := S ∩ Metric.ball d R) (fun _ _ => norm_nonneg _) x)
    have hmono := integral_mono_of_nonneg
      (ae_of_all μ fun x => Set.indicator_nonneg (f := g) (s := S)
        (fun _ _ => norm_nonneg _) x)
      hsumint (ae_of_all μ hle)
    have hsum_eq : (∑ c ∈ s, ∫ x, (S ∩ Metric.ball c R).indicator g x ∂μ) =
        ∑ c ∈ s, ∫ x in S ∩ Metric.ball c R, g x ∂μ := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [integral_indicator (hSm.inter Metric.isOpen_ball.measurableSet)]
    rw [integral_indicator hSm, integral_finsetSum s hsummand_int, hsum_eq] at hmono
    calc
      ∫ x in S, g x ∂μ ≤ ∑ c ∈ s, ∫ x in S ∩ Metric.ball c R, g x ∂μ := hmono
      _ ≤ ∑ c ∈ s, D := Finset.sum_le_sum hpiece
      _ = (s.card : ℝ) * D := by
        rw [Finset.sum_const, nsmul_eq_mul]
  · have hzero : ∫ x in S, g x ∂μ = 0 := integral_undef hInt
    rw [hzero]
    exact mul_nonneg (Nat.cast_nonneg _) hD

end Integration
end Analysis
end DifferentialGeometry

end
