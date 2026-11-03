module

public import DifferentialGeometry.Analysis.Calculus.HadamardJets
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_iteratedFDeriv_comp_zero_le {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {Θ : E × (E × (E →L[ℝ] E)) → F}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ0 : ∀ y, Θ (y, 0) = 0) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : E → E × (E →L[ℝ] E)) (V : Set E),
      IsOpen V → ContDiffOn ℝ ∞ ζ V → ∀ x ∈ V, x ∈ K →
      (∀ i ≤ l, ‖iteratedFDeriv ℝ i ζ x‖ ≤ 1) →
      ‖iteratedFDeriv ℝ l (fun y => Θ (y, ζ y)) x‖ ≤
        C * ∑ i ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ i ζ x‖ := by
  have hS : IsCompact (K ×ˢ Metric.closedBall (0 : E × (E →L[ℝ] E)) 1) :=
    hK.prod (isCompact_closedBall _ _)
  have hb : ∀ i : ℕ, ∃ B : ℝ,
      ∀ p ∈ K ×ˢ Metric.closedBall (0 : E × (E →L[ℝ] E)) 1,
        ‖iteratedFDeriv ℝ i Θ p‖ ≤ B := fun i =>
    hS.exists_bound_of_continuousOn
      ((hΘ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn)
  choose B hB using hb
  let M : ℝ := ∑ i ∈ Finset.range (l + 2), |B i|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : ∀ i ≤ l + 1, ∀ y ∈ K, ∀ z : E × (E →L[ℝ] E), ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i Θ (y, z)‖ ≤ M := by
    intro i hi y hy z hz
    have h1 := hB i (y, z) ⟨hy, by simpa using hz⟩
    exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  obtain ⟨C, hC0, hC⟩ :=
    DifferentialGeometry.RicciFlow.LongTime.hadamard_jets (Z := E × (E →L[ℝ] E))
      (Ks := K) (M := M) hM0 l
  refine ⟨C, hC0, ?_⟩
  intro ζ V hV hζ x hxV hxK hjet
  exact hC F Θ hΘ hΘ0 hM ζ V hV hζ x hxV hxK hjet

end DifferentialGeometry.Analysis
