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

theorem smooth_localBall_L2_pointwise_embedding_supercritical
    (m : ℕ) (hdm : (d : ℝ) < 2 * m)
    {x₀ : EuN} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : EuN → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
        ∀ x ∈ Metric.ball x₀ (R / 4),
          ‖f x‖ ≤ C *
            ∑ j ∈ Finset.range (m + 1),
              (eLpNorm (fun z => ‖iteratedFDeriv ℝ j f z‖) 2
                (volume.restrict (Metric.ball x₀ R))).toReal := by
  exact exists_local_pointwise_sup_bound_of_iterated_eLpNorm (F := ℝ) (m := m) hdm hR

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

omit [NeZero d] in
private theorem eLpNorm_iteratedFDeriv_smul_le
    {x₀ : EuN} {R : ℝ}
    {χ f : EuN → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (j : ℕ)
    (hχ_bound : ∀ i ≤ j, ∀ x : EuN, ‖iteratedFDeriv ℝ i χ x‖ ≤ Cχ) :
    eLpNorm (fun z => ‖iteratedFDeriv ℝ j (fun y => χ y * f y) z‖) 2
        (volume.restrict (Metric.ball x₀ R)) ≤
      ∑ i ∈ Finset.range (j + 1),
        ENNReal.ofReal ((j.choose i : ℝ) * Cχ) *
          eLpNorm (fun z => ‖iteratedFDeriv ℝ (j - i) f z‖) 2
            (volume.restrict (Metric.ball x₀ R)) := by
  classical
  exact DifferentialGeometry.Analysis.Calculus.eLpNorm_iteratedFDeriv_mul_le
    hχ hf hCχ j hχ_bound

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
