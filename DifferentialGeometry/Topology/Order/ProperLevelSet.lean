module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace DifferentialGeometry.Topology

theorem levelSet_nonempty_isCompact_of_isProper
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {f : X → ℝ} (hf : IsProperMap f) (hcont : Continuous f)
    {C : Set X} (hC : IsPreconnected C) (hclosed : IsClosed C)
    {y : X} (hy : y ∈ C) {A B : ℝ} (hyA : f y ≤ A) (hAB : A ≤ B)
    (_hCnoncompact : ¬ IsCompact C) (hupper : ∃ z ∈ C, B < f z) :
    (f ⁻¹' {B} ∩ C).Nonempty ∧ IsCompact (f ⁻¹' {B} ∩ C) := by
  obtain ⟨z, hz, hzB⟩ := hupper
  have hmem : B ∈ f '' C :=
    hC.intermediate_value hy hz hcont.continuousOn ⟨hyA.trans hAB, hzB.le⟩
  obtain ⟨p, hpC, hfp⟩ := hmem
  refine ⟨⟨p, ?_, hpC⟩, ?_⟩
  · simpa using hfp
  · exact (hf.isCompact_preimage isCompact_singleton).inter_right hclosed

end DifferentialGeometry.Topology
