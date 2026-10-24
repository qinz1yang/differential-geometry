import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.HigherOrder
import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace EuclideanIteratedEmbedding

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {d : ℕ} [NeZero d]

local notation "EuN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem exists_contDiffOn_ae_eq_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ∃ v : EuN → ℝ, ContDiffOn ℝ m v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  by_cases hd : d = 0
  · subst d
    have heq : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
    exact ⟨u, heq ▸ contDiffOn_const, EventuallyEq.rfl⟩
  · let : NeZero d := ⟨hd⟩
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_contDiffOn_ae_eq_of_memWkp
      (d := d) hΩ (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) hkm hu

omit [NeZero d] in
theorem contDiffOn_of_continuousOn_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k) (hu_cont : ContinuousOn u Ω)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ContDiffOn ℝ m u Ω := by
  obtain ⟨v, hv, huv⟩ := exists_contDiffOn_ae_eq_of_memWkp_two hΩ hkm hu
  exact hv.congr (Measure.eqOn_open_of_ae_eq huv hΩ hu_cont hv.continuousOn)

end EuclideanIteratedEmbedding
end Sobolev
end Analysis
end DifferentialGeometry

end
