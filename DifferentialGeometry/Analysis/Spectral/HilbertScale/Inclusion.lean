module

public import DifferentialGeometry.Analysis.Spectral.HilbertScale.Diagonal

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace WeightedL2

variable {ι : Type*} {w v u : ι → ℝ}

def inclusion [PositiveWeights w] [PositiveWeights v]
    (hwv : ∀ i, w i ≤ v i) : WeightedL2 v →L[ℝ] WeightedL2 w :=
  _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion w v
    (fun i => PositiveWeights.pos i) (fun i => PositiveWeights.pos i) hwv

@[simp] lemma inclusion_coeff [PositiveWeights w] [PositiveWeights v]
    (hwv : ∀ i, w i ≤ v i) (S : WeightedL2 v) :
    (inclusion (w := w) (v := v) hwv S).coeff = S.coeff := rfl

@[simp] lemma inclusion_coeff_apply [PositiveWeights w] [PositiveWeights v]
    (hwv : ∀ i, w i ≤ v i) (S : WeightedL2 v) (i : ι) :
    (inclusion (w := w) (v := v) hwv S).coeff i = S.coeff i := rfl

theorem norm_inclusion_apply_le [PositiveWeights w] [PositiveWeights v]
    (hwv : ∀ i, w i ≤ v i) (S : WeightedL2 v) :
    ‖inclusion (w := w) (v := v) hwv S‖ ≤ ‖S‖ :=
  _root_.DifferentialGeometry.Analysis.WeightedL2.norm_inclusion_apply_le w v
    (fun i => PositiveWeights.pos i) (fun i => PositiveWeights.pos i) hwv S

theorem inclusion_opNorm_le_one [PositiveWeights w] [PositiveWeights v]
    (hwv : ∀ i, w i ≤ v i) :
    ‖inclusion (w := w) (v := v) hwv‖ ≤ 1 :=
  _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion_opNorm_le_one w v
    (fun i => PositiveWeights.pos i) (fun i => PositiveWeights.pos i) hwv

theorem inclusion_injective [PositiveWeights w] [PositiveWeights v]
    (hwv : ∀ i, w i ≤ v i) :
    Function.Injective (inclusion (w := w) (v := v) hwv) :=
  _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion_injective w v
    (fun i => PositiveWeights.pos i) (fun i => PositiveWeights.pos i) hwv

theorem inclusion_refl [PositiveWeights w] :
    inclusion (w := w) (v := w) (fun i => le_refl (w i)) =
      ContinuousLinearMap.id ℝ (WeightedL2 w) :=
  _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion_refl w
    (fun i => PositiveWeights.pos i)

theorem inclusion_trans [PositiveWeights w] [PositiveWeights v] [PositiveWeights u]
    (hwv : ∀ i, w i ≤ v i) (hvu : ∀ i, v i ≤ u i) :
    inclusion (w := w) (v := u) (fun i => (hwv i).trans (hvu i)) =
      (inclusion (w := w) (v := v) hwv).comp
        (inclusion (w := v) (v := u) hvu) :=
  _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion_trans w v u
    (fun i => PositiveWeights.pos i) (fun i => PositiveWeights.pos i)
    (fun i => PositiveWeights.pos i) hwv hvu

end WeightedL2
end Spectral
end Analysis
end DifferentialGeometry

end
