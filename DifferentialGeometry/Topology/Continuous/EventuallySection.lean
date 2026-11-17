module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology

namespace DifferentialGeometry.Topology

theorem eventually_section_mem {X : Type*} [TopologicalSpace X] {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) {s : ℝ × ℝ → X} (hsc : ContinuousOn s V) {a b : ℝ} (hab : (a, b) ∈ V)
    {G : Set X} (hG : G ∈ 𝓝 (s (a, b))) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (a, b + ε) ∈ V ∧ s (a, b + ε) ∈ G := by
  have hι : Tendsto (fun ε : ℝ => (a, b + ε)) (𝓝 0) (𝓝 (a, b)) := by
    have h := (continuous_const.prodMk (continuous_const.add continuous_id) :
      Continuous fun ε : ℝ => (a, b + ε)).tendsto 0
    simpa using h
  exact (hι.eventually (hV.mem_nhds hab)).and
    (((hsc.continuousAt (hV.mem_nhds hab)).tendsto.comp hι).eventually_mem hG)

end DifferentialGeometry.Topology
