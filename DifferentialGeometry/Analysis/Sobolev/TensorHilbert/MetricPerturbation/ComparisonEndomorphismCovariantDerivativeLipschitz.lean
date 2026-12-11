module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ComparisonEndomorphismCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.InverseH2
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.SmoothCoreIdentification

public section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_lipschitz_endoSlotZero_metricComparisonDifferenceEndomorphismField
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖appHs (I := I) (M := M) g 4 4 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3
                (metricComparisonDifferenceEndomorphismField (I := I) g gT)) -
            appHs (I := I) (M := M) g 4 4 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3
                (metricComparisonDifferenceEndomorphismField (I := I) g gU))‖ ≤
          C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
            CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
  obtain ⟨ρLip, C, hρLip, hC, hLip⟩ :=
    exists_inverseMetricPerturbationCorrectionH2_lipschitz_bound (I := I) (M := M) hDim g
  obtain ⟨ρCore, _, hρCore, _, hCore⟩ :=
    exists_inverseMetricPerturbationCorrectionH2_norm_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min ρLip ρCore
  have hρ : 0 < ρ := lt_min hρLip hρCore
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let TH2 :=
    CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T
  let UH2 :=
    CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U
  have hTLip : ‖TH2‖ ≤ ρLip :=
    hT.trans (min_le_left ρLip ρCore)
  have hULip : ‖UH2‖ ≤ ρLip :=
    hU.trans (min_le_left ρLip ρCore)
  have hTCore : ‖TH2‖ ≤ ρCore :=
    hT.trans (min_le_right ρLip ρCore)
  have hUCore : ‖UH2‖ ≤ ρCore :=
    hU.trans (min_le_right ρLip ρCore)
  have hTsmall :
      ‖metricPerturbationOperatorH2 (I := I) (M := M) g TH2‖ < 1 :=
    (hCore TH2 hTCore).1.trans_lt (by norm_num)
  have hUsmall :
      ‖metricPerturbationOperatorH2 (I := I) (M := M) g UH2‖ < 1 :=
    (hCore UH2 hUCore).1.trans_lt (by norm_num)
  have hTcore :=
    Intrinsic.DeTurck.PrincipalOperator.inverseMetricPerturbationCorrectionH2_apply_smoothCore (I := I) (M := M)
      hDim g gT T hTtie hTsmall
  have hUcore :=
    Intrinsic.DeTurck.PrincipalOperator.inverseMetricPerturbationCorrectionH2_apply_smoothCore (I := I) (M := M)
      hDim g gU U hUtie hUsmall
  rw [← hTcore, ← hUcore]
  exact hLip TH2 UH2 hTLip hULip

end Sobolev
end Analysis
end DifferentialGeometry

end
