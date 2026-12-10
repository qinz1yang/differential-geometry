module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Lifting

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev (covariantJetNormSq)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_lowerScaleSecondOrderCoefficient_background_smallPerturbation_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
      let A := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ
      (∀ x : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq
            (I := I) (M := M) g 4 2 x
            (A.secondOrderCoefficient.toSection x) ≤ (C * R) ^ 2) ∧
        covariantJetNormSq (I := I) (M := M) g 2
          A.secondOrderCoefficient ≤ (C * R) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hdiag⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.exists_lowerScaleSecondOrderCoefficient_smallPerturbation_secondOrder_bound
      (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R hR0 hRρ hTHs
  have hcoeff :
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB T
          (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ).secondOrderCoefficient =
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g T
          (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ).secondOrderCoefficient := by
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.secondOrderCoefficient_eq,
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.secondOrderCoefficient_eq]
  dsimp only
  rw [hcoeff]
  exact hdiag T hT hδ_le hδ0 hδ hδZ hR0 hRρ hTHs

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Lifting

end
