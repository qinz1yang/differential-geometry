module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevBanach
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.SupportAndDomain.IteratedSobolevHalfSpace

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem MemWkpHalfSpace.exists_limit_of_wkpNormHalfSpace_cauchy
    {Ω : Set E} (hΩ : IsHalfSpaceRelOpen (d := d) Ω)
    (k : ℕ) (p : ℝ≥0∞) (hp_one : 1 ≤ p)
    {u : ℕ → E → ℝ}
    (hu_mem : ∀ n, MemWkpHalfSpace (d := d) k p (u n) Ω)
    (hu_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormHalfSpace (d := d) k p (fun x => u m x - u n x) Ω ≤
        ENNReal.ofReal ε) :
    ∃ u_lim : E → ℝ,
      MemWkpHalfSpace (d := d) k p u_lim Ω ∧
      Filter.Tendsto
        (fun n => wkpNormHalfSpace (d := d) k p (fun x => u n x - u_lim x) Ω)
        Filter.atTop (𝓝 0) := by
  exact MemWkp.exists_limit_of_wkpNorm_cauchy (interiorHalfSpace_isOpen hΩ) k p hp_one
    hu_mem hu_cauchy

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
