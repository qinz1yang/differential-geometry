module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open scoped ContDiff
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

def backwardFlowSequence (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) :
    PointedFlowSeq.{u, uE, uH} (I := I) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact { D := DifferentialGeometry.Geometry.Neck.ancientTimeInterval
          term := fun i => curvatureNormalizedFlow F rfl rfl (-tau i) (tau i)⁻¹
            (inv_pos.mpr (htau i)) (neg_nonpos.mpr (htau i).le) (q i) }

theorem backwardFlowSequence_metric
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) (i : ℕ) (t : ℝ) :
    ((backwardFlowSequence F tau htau q).term i).S.metric t =
      scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i))
        (F.S.metric (tau i * (t - 1))) := by
  change scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i)) (F.S.metric (-tau i + t / (tau i)⁻¹)) = _
  congr 2
  rw [div_inv_eq_mul]
  ring

theorem backwardFlowSequence_atZero
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) :
    (backwardFlowSequence F tau htau q).atZero = backwardSliceSequence F tau htau q := by
  simp only [backwardFlowSequence, PointedFlowSeq.atZero, PointedFlowSeq.atTime,
    PointedFlowData.atTime, curvatureNormalizedFlow, curvatureNormalizedSolution,
    parabolicSolution, backwardSliceSequence,
    parabolicTime_zero]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
