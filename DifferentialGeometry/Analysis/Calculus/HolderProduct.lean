module

public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

variable {X : Type*} [PseudoEMetricSpace X] {ι : Type*} [Fintype ι]
  {Y : ι → Type*} [∀ i, PseudoEMetricSpace (Y i)] {s : Set X}
  {f : X → (i : ι) → Y i} {α : ℝ≥0}

theorem exists_holderOnWith_pi_of_components
    (hf : ∀ i, ∃ K : ℝ≥0, HolderOnWith K α (fun x => f x i) s) :
    ∃ K : ℝ≥0, HolderOnWith K α f s := by
  classical
  choose K hK using hf
  refine ⟨∑ i, K i, ?_⟩
  intro x hx y hy
  apply edist_pi_le_iff.mpr
  intro i
  exact (hK i x hx y hy).trans (by
    gcongr
    exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))

end DifferentialGeometry.Analysis.Calculus
