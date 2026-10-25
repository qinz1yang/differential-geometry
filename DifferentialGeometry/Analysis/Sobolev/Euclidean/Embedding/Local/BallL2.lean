import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.HigherOrder
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Local.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "EuN" => EuclideanSpace ℝ (Fin d)

theorem smooth_localBall_L2_pointwise_embedding
    {K : ℕ} (hdK : (d : ℝ) < 2 * K)
    {x₀ : EuN} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : EuN → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
        ∀ x ∈ Metric.ball x₀ (R / 4),
          ‖f x‖ ≤ C *
            ∑ j ∈ Finset.range (2 * K + 1),
              (eLpNorm (fun z => ‖iteratedFDeriv ℝ j f z‖) 2
                (volume.restrict (Metric.ball x₀ R))).toReal := by
  have hdK' : (d : ℝ) < 2 * ((2 * K : ℕ) : ℝ) := by push_cast; linarith
  exact exists_local_pointwise_sup_bound_of_iterated_eLpNorm (F := ℝ) (m := 2 * K) hdK' hR

theorem smooth_localBall_L2_pointwise_embedding_sharp
    (a : ℕ) (hda : (d : ℝ) < 2 * (2 * a))
    {x₀ : EuN} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : EuN → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
        ∀ x ∈ Metric.ball x₀ (R / 4),
          ‖f x‖ ≤ C *
            ∑ j ∈ Finset.range (2 * a + 1),
              (eLpNorm (fun z => ‖iteratedFDeriv ℝ j f z‖) 2
                (volume.restrict (Metric.ball x₀ R))).toReal := by
  have hda' : (d : ℝ) < 2 * ((2 * a : ℕ) : ℝ) := by push_cast; linarith
  exact exists_local_pointwise_sup_bound_of_iterated_eLpNorm (F := ℝ) (m := 2 * a) hda' hR

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
