module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Analysis.Calculus.Inverse.ParameterizedInverse
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Function ContinuousMap

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F]

theorem uniformContinuous_of_continuous_unit_periodic {f : ℝ → F}
    (hc : Continuous f) (hp : Periodic f 1) : UniformContinuous f := by
  simpa using Function.Periodic.uniformContinuous one_ne_zero hc hp

theorem exists_bound_of_continuous_unit_periodic {f : ℝ → F}
    (hc : Continuous f) (hp : Periodic f 1) : ∃ B : ℝ, 0 < B ∧ ∀ x, ‖f x‖ ≤ B := by
  let fbar : C(UnitAddCircle, F) := ⟨hp.lift, hc.quotient_liftOn' _⟩
  refine ⟨‖fbar‖ + 1, by positivity, fun x => ?_⟩
  exact (fbar.norm_coe_le_norm (x : UnitAddCircle)).trans (by linarith)

theorem affinePeriodic_sub_id {ψ : ℝ → ℝ} (hψ : ∀ t, ψ (t + 1) = ψ t + 1) :
    Periodic (fun t => ψ t - t) 1 := by
  intro t
  change ψ (t + 1) - (t + 1) = ψ t - t
  rw [hψ]
  ring

theorem uniformContinuous_affinePeriodic {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hψ : ∀ t, ψ (t + 1) = ψ t + 1) : UniformContinuous ψ := by
  have h := (Function.Periodic.uniformContinuous one_ne_zero (hc.sub continuous_id)
    (affinePeriodic_sub_id hψ)).add uniformContinuous_id
  simpa only [Pi.sub_apply, id_eq, sub_add_cancel] using h

theorem bijective_of_hasDerivAt_sign {f f' : ℝ → ℝ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 < (ε : ℝ) * f' x)
    (hper : ∀ x (n : ℤ), f (x + n) = f x + ε * n) : Function.Bijective f := by
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hg : Function.Bijective (fun x => (ε : ℝ) * f x) := by
    refine bijective_of_deriv_pos_of_add_int (fun x => ?_) (fun x n => ?_)
    · rw [((hf x).const_mul (ε : ℝ)).deriv]
      exact hpos x
    · rw [hper, mul_add, ← mul_assoc, hε2, one_mul]
  have hmul : Function.Bijective (fun y : ℝ => (ε : ℝ) * y) := by
    refine ⟨fun y y' h => ?_, fun y => ⟨ε * y, by simp only [← mul_assoc, hε2, one_mul]⟩⟩
    have := congrArg (fun z => (ε : ℝ) * z) h
    simpa only [← mul_assoc, hε2, one_mul] using this
  have hcomp : f = (fun y : ℝ => (ε : ℝ) * y) ∘ (fun x => (ε : ℝ) * f x) := by
    funext x
    simp only [Function.comp, ← mul_assoc, hε2, one_mul]
  rw [hcomp]
  exact hmul.comp hg

theorem surjective_of_add_int {f : ℝ → ℝ} (hf : Continuous f)
    (hper : ∀ x (n : ℤ), f (x + n) = f x + n) : Function.Surjective f := by
  intro y
  obtain ⟨n, hn⟩ := exists_int_gt (|y - f 0|)
  have ha : f (0 + (-n : ℤ)) ≤ y := by
    rw [hper]
    push_cast
    linarith [neg_abs_le (y - f 0)]
  have hb : y ≤ f (0 + (n : ℤ)) := by
    rw [hper]
    linarith [le_abs_self (y - f 0)]
  have hle : (0 : ℝ) + (-n : ℤ) ≤ 0 + (n : ℤ) := by
    push_cast
    linarith [abs_nonneg (y - f 0)]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hle hf.continuousOn ⟨ha, hb⟩
  exact ⟨c, hc⟩

end DifferentialGeometry.Analysis
