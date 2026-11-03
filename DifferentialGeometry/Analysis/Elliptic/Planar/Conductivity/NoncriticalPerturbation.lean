module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Analysis.Integration.LocalNonvanishing

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_l2_threshold_for_nonzero_at_center_of_uniform_holder
    (R : ℝ) (hR : 0 < R) (H : ℝ≥0) (e : V) (he : ‖e‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : V → V,
      (∀ x ∈ Metric.ball (0 : V) R, ∀ y ∈ Metric.ball (0 : V) R,
        ‖G x - G y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) →
      IntegrableOn (fun x => ‖G x - e‖ ^ 2) (Metric.ball (0 : V) R) volume →
      (∫ x in Metric.ball (0 : V) R, ‖G x - e‖ ^ 2) < ε →
      G 0 ≠ 0 := by
  obtain ⟨epsilon, hepsilon, hthreshold⟩ :=
    exists_integral_sq_threshold_of_holder (X := V) (Y := V)
      (R := R) (alpha := 1 / 2) (H := (H : ℝ)) hR (by norm_num) H.coe_nonneg he
  refine ⟨epsilon, hepsilon, ?_⟩
  intro G hHolder hInt hError
  exact hthreshold G hHolder hInt hError

end DifferentialGeometry.Analysis
