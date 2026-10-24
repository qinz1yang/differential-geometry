import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Distribution
import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient
import DifferentialGeometry.Analysis.Sobolev.DifferenceQuotient.WeakDerivativeExistence

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem hasWeakPartialDeriv_of_diffQuot_uniform_bound_univ
    {w : E → ℝ}
    (hw_l2 : MemLp w 2 (volume : Measure E))
    (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (diffQuot k h w) 2 (volume : Measure E) ≤ ENNReal.ofReal M) :
    ∃ g : E → ℝ,
      MemLp g 2 (volume : Measure E) ∧
      DeGiorgi.HasWeakPartialDeriv (d := d) k g w (Set.univ) ∧
      eLpNorm g 2 (volume : Measure E) ≤ ENNReal.ofReal M := by
  have hu : MemLp w 2 ((volume : Measure E).restrict (Set.univ : Set E)) := by
    rw [Measure.restrict_univ]
    exact hw_l2
  have hthick : Metric.cthickening h₀ (closure (Set.univ : Set E)) ⊆ Set.univ := by
    simp
  have hb := exists_memLp_hasWeakPartialDeriv_of_uniform_diffQuot_bound
    (Ω := Set.univ) (Ω'' := Set.univ) isOpen_univ isOpen_univ hh₀ hthick hu k hM_nn ?_
  · rcases hb with ⟨g, hg_mem, hg_weak, hg_norm⟩
    refine ⟨g, ?_, hg_weak, ?_⟩
    · rwa [Measure.restrict_univ] at hg_mem
    · rwa [Measure.restrict_univ] at hg_norm
  · intro h hhpos hhle
    rw [Measure.restrict_univ]
    exact h_bdd h hhpos hhle


end DifferentialGeometry.Analysis.Sobolev
