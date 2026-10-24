import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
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
theorem hasWeakPartialDeriv_of_diffQuot_uniform_bound_local
    {Ω : Set E} (hΩ_open : IsOpen Ω)
    {Ω'' : Set E} (hΩ''_open : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω''))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (h_room : Metric.cthickening h₀ (closure Ω'') ⊆ Ω)
    {w : E → ℝ}
    (hw_l2 : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) {M : ℝ} (hM_nn : 0 ≤ M)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (diffQuot k h w) 2 ((volume : Measure E).restrict Ω'')
        ≤ ENNReal.ofReal M) :
    ∃ g : E → ℝ,
      MemLp g 2 ((volume : Measure E).restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv (d := d) k g w Ω'' ∧
      eLpNorm g 2 ((volume : Measure E).restrict Ω'') ≤ ENNReal.ofReal M := by
  let _ := hΩ''_compact_closure
  exact exists_memLp_hasWeakPartialDeriv_of_uniform_diffQuot_bound
    hΩ_open hΩ''_open hh₀ h_room hw_l2 k hM_nn h_bdd


end DifferentialGeometry.Analysis.Sobolev
