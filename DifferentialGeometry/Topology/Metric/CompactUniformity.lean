module

public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal Topology Uniformity

namespace DifferentialGeometry
namespace Topology
namespace Metric

theorem exists_pos_forall_dist_lt_of_edist_lt_of_compact {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace X] [PseudoEMetricSpace X]
    (hE : PseudoEMetricSpace.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (hM : PseudoMetricSpace.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, (0 : ℝ≥0∞) < δ ∧ ∀ (x y : X), edist x y < δ → dist x y < ε := by
  have hsame : PseudoEMetricSpace.toUniformSpace (α := X) =
      PseudoMetricSpace.toUniformSpace (α := X) :=
    unique_uniformity_of_compact hE hM
  have hmem : {p : X × X | dist p.1 p.2 < ε} ∈
      @uniformity X (PseudoEMetricSpace.toUniformSpace (α := X)) := by
    rw [hsame]
    exact dist_mem_uniformity hε
  rcases (uniformity_basis_edist_nnreal (α := X)).mem_iff.mp hmem with
    ⟨δ, hδ, hδsub⟩
  refine ⟨δ, ENNReal.coe_pos.2 hδ, ?_⟩
  intro x y hxy
  have hpair : (x, y) ∈ {p : X × X | edist p.1 p.2 < (δ : ℝ≥0∞)} := hxy
  simpa using hδsub hpair

end Metric
end Topology
end DifferentialGeometry
