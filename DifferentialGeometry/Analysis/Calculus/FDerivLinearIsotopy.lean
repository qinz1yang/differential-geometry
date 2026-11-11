module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_relative_derivative_bound {f : E → F}
    (L : E ≃L[ℝ] F) (hf : HasFDerivAt f L.toContinuousLinearMap 0)
    (hzero : f 0 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.ball (0 : E) ε,
      ‖f x - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖ := by
  have herr : (fun x : E => f x - L x) =o[𝓝 (0 : E)] (fun x : E => x) := by
    convert hf.isLittleO using 1 <;>
      simp only [hzero, sub_zero, ContinuousLinearEquiv.coe_coe]
  have hbig : (fun x : E => x) =O[𝓝 (0 : E)] (fun x : E => L x) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨‖L.symm.toContinuousLinearMap‖, Filter.Eventually.of_forall ?_⟩
    intro x
    have h := L.symm.toContinuousLinearMap.le_opNorm (L x)
    simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using h
  exact Metric.eventually_nhds_iff_ball.mp
    ((herr.trans_isBigO hbig).bound (by norm_num : (0 : ℝ) < 1 / 2))

theorem derivative_blend_ne_zero {f : E → F}
    (L : E ≃L[ℝ] F) (t : unitInterval) {x : E} (hx : x ≠ 0)
    (hbound : ‖f x - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖) :
    L x + (t : ℝ) • (f x - L x) ≠ 0 := by
  have hL : L x ≠ 0 := fun h => hx (L.injective (h.trans (map_zero L).symm))
  have hsmall : ‖(t : ℝ) • (f x - L x)‖ < ‖L x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    calc
      (t : ℝ) * ‖f x - L x‖ ≤ ‖f x - L x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) t.property.2
      _ ≤ (1 / 2 : ℝ) * ‖L x‖ := hbound
      _ < ‖L x‖ := by nlinarith [norm_pos_iff.mpr hL]
  intro h
  have heq : (t : ℝ) • (f x - L x) = -L x := by
    rw [add_comm] at h
    exact add_eq_zero_iff_eq_neg.mp h
  rw [heq, norm_neg] at hsmall
  exact (lt_irrefl _ hsmall)

theorem exists_forall_unitInterval_blend_ne_zero_of_hasFDerivAt {f : E → F}
    (L : E ≃L[ℝ] F) (hf : HasFDerivAt f L.toContinuousLinearMap 0)
    (hzero : f 0 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : unitInterval, ∀ x ∈ Metric.ball (0 : E) ε,
      x ≠ 0 → L x + (t : ℝ) • (f x - L x) ≠ 0 := by
  obtain ⟨ε, hε, hb⟩ := exists_relative_derivative_bound L hf hzero
  exact ⟨ε, hε, fun t x hx hne => derivative_blend_ne_zero L t hne (hb x hx)⟩

end DifferentialGeometry.Analysis
