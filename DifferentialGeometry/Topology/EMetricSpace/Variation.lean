module

public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Topology

theorem eVariationOn_comp_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {L : ℝ≥0} (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y)
    (γ : ℝ → X) (s : Set ℝ) :
    eVariationOn (f ∘ γ) s ≤ (L : ℝ≥0∞) * eVariationOn γ s := by
  unfold eVariationOn
  refine iSup_le fun p => ?_
  calc
    _ ≤ ∑ i ∈ Finset.range p.1,
        (L : ℝ≥0∞) * edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)) :=
      Finset.sum_le_sum fun i _ => hf _ _
    _ = (L : ℝ≥0∞) * ∑ i ∈ Finset.range p.1,
        edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_right (α := ℝ≥0∞)
      (le_iSup (fun q : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s} =>
        ∑ i ∈ Finset.range q.1,
          edist (γ (q.2.1 (i + 1))) (γ (q.2.1 i))) p) (L : ℝ≥0∞)

theorem eVariationOn_comp_le_of_forall_mem {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {L : ℝ≥0} {s : Set ℝ} {γ : ℝ → X}
    (hf : ∀ x ∈ s, ∀ y ∈ s,
      edist (f (γ x)) (f (γ y)) ≤ (L : ℝ≥0∞) * edist (γ x) (γ y)) :
    eVariationOn (f ∘ γ) s ≤ (L : ℝ≥0∞) * eVariationOn γ s := by
  unfold eVariationOn
  refine iSup_le fun p => ?_
  calc
    _ ≤ ∑ i ∈ Finset.range p.1,
        (L : ℝ≥0∞) * edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)) :=
      Finset.sum_le_sum fun i _ =>
        hf _ (p.2.2.2 (i + 1)) _ (p.2.2.2 i)
    _ = (L : ℝ≥0∞) * ∑ i ∈ Finset.range p.1,
        edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_right (α := ℝ≥0∞)
      (le_iSup (fun q : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s} =>
        ∑ i ∈ Finset.range q.1,
          edist (γ (q.2.1 (i + 1))) (γ (q.2.1 i))) p) (L : ℝ≥0∞)

end DifferentialGeometry.Topology
