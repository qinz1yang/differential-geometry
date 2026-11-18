module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis

open Filter MeasureTheory
open scoped Topology

theorem exists_pos_density_ae_zero_not_eq_zero :
    ∃ ρ Sq : Real -> Real,
      (∀ x : Real, 0 < ρ x) ∧ (∀ x : Real, 0 ≤ Sq x) ∧
        (∀ᵐ x ∂(volume : Measure Real), ρ x * Sq x = 0) ∧
        (¬ ∀ x : Real, Sq x = 0) ∧ ¬ Continuous Sq := by
  refine ⟨fun _ => 1, Set.indicator ({0} : Set Real) (fun _ => (1 : Real)),
    fun _ => zero_lt_one, fun x => ?_, ?_, ?_, ?_⟩
  · by_cases hx : x = 0 <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  · rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null ?_
      (show (volume : Measure Real) ({0} : Set Real) = 0 from Real.volume_singleton)
    intro x hx
    by_contra hx0
    exact hx (by simp [Set.indicator_of_notMem, hx0])
  · intro hone
    have h0 : ({0} : Set Real).indicator (fun _ => (1 : Real)) 0 = 0 := hone 0
    have h1 : ({0} : Set Real).indicator (fun _ => (1 : Real)) 0 = 1 := by simp
    rw [h1] at h0
    exact one_ne_zero h0
  · intro hc
    have hlim1 : Tendsto (Set.indicator ({0} : Set Real) (fun _ => (1 : Real)))
        (𝓝[≠] (0 : Real))
        (𝓝 (Set.indicator ({0} : Set Real) (fun _ => (1 : Real)) 0)) :=
      hc.continuousAt.tendsto.mono_left inf_le_left
    have hlim0 : Tendsto (Set.indicator ({0} : Set Real) (fun _ => (1 : Real)))
        (𝓝[≠] (0 : Real)) (𝓝 (0 : Real)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Set.indicator_of_notMem hx (fun _ => (1 : Real))).symm
    have hz := tendsto_nhds_unique hlim1 hlim0
    have h1 : ({0} : Set Real).indicator (fun _ => (1 : Real)) 0 = 1 := by simp
    rw [h1] at hz
    exact one_ne_zero hz

theorem exists_zero_density_integral_zero_not_eq_zero :
    ∃ ρ Sq : Real -> Real,
      (∀ x : Real, 0 ≤ ρ x) ∧ (∀ x : Real, 0 ≤ Sq x) ∧
        Continuous ρ ∧ Continuous Sq ∧
        (∫ x, ρ x * Sq x ∂(volume : Measure Real)) = 0 ∧
        ¬ ∀ x : Real, Sq x = 0 := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ => le_refl 0, fun _ => zero_le_one,
    continuous_const, continuous_const, ?_, ?_⟩
  · simp
  · intro h
    exact one_ne_zero (h 0)

end DifferentialGeometry.Analysis
