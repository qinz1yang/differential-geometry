module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry
namespace Topology

theorem continuousAt_argmin_of_unique_minimizer {P X : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [MetricSpace X]
    {K : Set X} (hK : IsCompact K)
    {f : P → X → ℝ} {c : P → X} {p₀ : P}
    (hf : Continuous (fun p : P × X => f p.1 p.2))
    (hmin : ∀ p, ∀ y ∈ K, f p (c p) ≤ f p y)
    (hmem : ∀ p, c p ∈ K)
    (huniq : ∀ y ∈ K, (∀ z ∈ K, f p₀ y ≤ f p₀ z) → y = c p₀) :
    Tendsto c (𝓝 p₀) (𝓝 (c p₀)) := by
  rw [tendsto_iff_seq_tendsto]
  intro seq hseq
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨cstar, hcstar_mem, φ, hφ_mono, hφ_tend⟩ :=
    hK.tendsto_subseq (x := fun n => c (seq (ns n))) (fun n => hmem (seq (ns n)))
  have hp_tend : Tendsto (fun n => seq (ns (φ n))) atTop (𝓝 p₀) :=
    hseq.comp (hns.comp hφ_mono.tendsto_atTop)
  have hcstar_min : ∀ y ∈ K, f p₀ cstar ≤ f p₀ y := by
    intro y hy
    have hpair : Tendsto
        (fun n => ((seq (ns (φ n)), c (seq (ns (φ n)))) : P × X)) atTop
        (𝓝 ((p₀, cstar) : P × X)) := hp_tend.prodMk_nhds hφ_tend
    have hLHS : Tendsto
        (fun n => f (seq (ns (φ n))) (c (seq (ns (φ n))))) atTop
        (𝓝 (f p₀ cstar)) :=
      (hf.tendsto ((p₀, cstar) : P × X)).comp hpair
    have hconst : Continuous (fun a : P => ((a, y) : P × X)) :=
      continuous_id.prodMk continuous_const
    have hRHS : Tendsto
        (fun n => f (seq (ns (φ n))) y) atTop (𝓝 (f p₀ y)) :=
      ((hf.comp hconst).tendsto p₀).comp hp_tend
    exact le_of_tendsto_of_tendsto hLHS hRHS
      (Eventually.of_forall (fun n => hmin (seq (ns (φ n))) y hy))
  refine ⟨φ, ?_⟩
  rw [huniq cstar hcstar_mem hcstar_min] at hφ_tend
  exact hφ_tend

end Topology
end DifferentialGeometry

end
