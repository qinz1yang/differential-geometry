module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Filter Set

namespace DifferentialGeometry

theorem exists_eventually_pos_lower_bound_of_compact_uniform_limit
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {Xn : ℕ → Type*} [∀ n, TopologicalSpace (Xn n)]
    {f : X → ℝ} {fn : ∀ n, Xn n → ℝ} {e : ∀ n, X → Xn n}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x)
    (he : ∀ᶠ n in atTop, Function.Surjective (e n))
    (hconv : TendstoUniformly (fun n x => fn n (e n x)) f atTop) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ x, c ≤ fn n x := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn
      ⟨Classical.arbitrary X, mem_univ _⟩ hf.continuousOn
    let c := f x₀ / 2
    have hc : 0 < c := half_pos (hpos x₀)
    have hclose : ∀ᶠ n in atTop, ∀ x, |fn n (e n x) - f x| < c := by
      rw [Metric.tendstoUniformly_iff] at hconv
      filter_upwards [hconv c hc] with n hn x
      simpa [Real.dist_eq, abs_sub_comm] using hn x
    refine ⟨c, hc, ?_⟩
    filter_upwards [he, hclose] with n hn hcn
    intro y
    obtain ⟨x, rfl⟩ := hn y
    have hfx : f x₀ ≤ f x := hmin (mem_univ x)
    have hlt := (abs_lt.mp (hcn x)).1
    dsimp only [c] at hlt ⊢
    linarith
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [he] with n hn x
    obtain ⟨y, -⟩ := hn x
    exact (hX ⟨y⟩).elim

end DifferentialGeometry
