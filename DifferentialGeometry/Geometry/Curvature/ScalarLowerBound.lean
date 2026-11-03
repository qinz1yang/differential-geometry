module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

universe u

theorem exists_pos_scalarBarrier_of_compact
    {M : Type u} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    (f : M → ℝ) (hf : Continuous f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : M, -3 / (2 * c) ≤ f x := by
  obtain ⟨x₀, -, hmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_isMinOn Set.univ_nonempty
      hf.continuousOn
  refine ⟨3 / (2 * (1 + |f x₀|)), by positivity, fun x => ?_⟩
  have hx : f x₀ ≤ f x := hmin (Set.mem_univ x)
  have hlow : -3 / (2 * (3 / (2 * (1 + |f x₀|)))) = -(1 + |f x₀|) := by
    field_simp
  rw [hlow]
  linarith [neg_abs_le (f x₀), abs_nonneg (f x₀), hx]

end DifferentialGeometry.Geometry.Curvature
