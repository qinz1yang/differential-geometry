module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

@[expose] public section

namespace DifferentialGeometry
namespace Analysis

open Filter Set
open scoped ContDiff

noncomputable section

theorem exists_contDiff_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (f : E → F) (c : E)
    (hf : ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ n f (Metric.ball c r)) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[nhds c] f := by
  rcases hf with ⟨r, hr, hfOn⟩
  have hK : IsCompact (Metric.closedBall c (r / 2)) := isCompact_closedBall c (r / 2)
  have hKU : Metric.closedBall c (r / 2) ⊆ Metric.ball c r :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨g, hg, -, hgeq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact hK Metric.isOpen_ball hKU hfOn
  have hc : c ∈ Metric.closedBall c (r / 2) := by
    rw [Metric.mem_closedBall, dist_self]
    linarith
  exact ⟨g, hg, hgeq.filter_mono (nhds_le_nhdsSet hc)⟩

end

end Analysis
end DifferentialGeometry
