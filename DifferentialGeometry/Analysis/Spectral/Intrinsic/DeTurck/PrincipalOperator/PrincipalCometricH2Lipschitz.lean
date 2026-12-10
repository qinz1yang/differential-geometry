module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.PrincipalCometricH2
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.InverseH2
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.SmoothCoreIdentification

public section

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_lipschitz_principalCometricOperatorH2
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
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖principalCometricOperatorH2 (I := I) (M := M) g gT -
            principalCometricOperatorH2 (I := I) (M := M) g gU‖ ≤
          C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
            Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
  obtain ⟨ρLip, C, hρLip, hC, hLip⟩ :=
    lowRegularityPrincipalOperatorH2_lipschitz_bound (I := I) (M := M) hDim g
  obtain ⟨ρCore, _, hρCore, _, hCore⟩ :=
    MetricPerturbation.exists_inverseMetricPerturbationCorrectionH2_norm_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min ρLip ρCore
  have hρ : 0 < ρ := lt_min hρLip hρCore
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let TH2 :=
    Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T
  let UH2 :=
    Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U
  have hTLip : ‖TH2‖ ≤ ρLip :=
    hT.trans (min_le_left ρLip ρCore)
  have hULip : ‖UH2‖ ≤ ρLip :=
    hU.trans (min_le_left ρLip ρCore)
  have hTCore : ‖TH2‖ ≤ ρCore :=
    hT.trans (min_le_right ρLip ρCore)
  have hUCore : ‖UH2‖ ≤ ρCore :=
    hU.trans (min_le_right ρLip ρCore)
  have hTsmall :
      ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g TH2‖ < 1 :=
    (hCore TH2 hTCore).1.trans_lt (by norm_num)
  have hUsmall :
      ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g UH2‖ < 1 :=
    (hCore UH2 hUCore).1.trans_lt (by norm_num)
  have hTcore :=
    lowRegularityPrincipalOperatorH2_apply_smoothCore (I := I) (M := M)
      hDim g gT T hTtie hTsmall
  have hUcore :=
    lowRegularityPrincipalOperatorH2_apply_smoothCore (I := I) (M := M)
      hDim g gU U hUtie hUsmall
  rw [← hTcore, ← hUcore]
  exact hLip TH2 UH2 hTLip hULip

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator

end
