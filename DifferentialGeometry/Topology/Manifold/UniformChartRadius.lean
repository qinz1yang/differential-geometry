module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace DifferentialGeometry
namespace Topology

theorem exists_uniform_chart_radius {X M H : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (γ : X → M) (hγ : Continuous γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, ∃ α : M,
      Metric.ball x r ⊆ γ ⁻¹' (chartAt H α).source := by
  classical
  let c : X → Set X := fun x => γ ⁻¹' (chartAt H (γ x)).source
  have hc_open : ∀ x, IsOpen (c x) := fun x =>
    (chartAt H (γ x)).open_source.preimage hγ
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, c x := by
    intro x _hx
    exact Set.mem_iUnion.2 ⟨x, by
      simp only [c, Set.mem_preimage]
      exact mem_chart_source H (γ x)⟩
  obtain ⟨r, hr_pos, hr⟩ :=
    lebesgue_number_lemma_of_metric (s := (Set.univ : Set X)) isCompact_univ hc_open hcover
  refine ⟨r, hr_pos, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hr x (Set.mem_univ x)
  exact ⟨γ y, hy⟩

end Topology
end DifferentialGeometry
