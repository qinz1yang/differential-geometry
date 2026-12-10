module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.Remainder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Regularity.AllOrders

public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Solution

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral (tensorResolventL2_isCompactOperator)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_jointly_smooth_ricci_deTurck_solution_for_short_time (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ {T : ℝ} (_hT : 0 < T) (_ : T ≤ T₀) (_hT1 : T ≤ 1),
        ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M)
            (g := g) (r := 0) (s := 2) (2 : ℝ) T)
            (F : ℝ → SmoothCcTensor g 0 2) (δ' : ℝ) (hδ_lt : δ' < 1)
            (hδ' : ∀ t : ℝ, DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g (F t)) δ'),
          F 0 = 0 ∧
          (∀ t ∈ Set.Icc (0 : ℝ) T,
            SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) (F t) =
              Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
                (show (0 : ℝ) ≤ (2 : ℝ) by norm_num) (timeH1.toFun u t)) ∧
          (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
            HasDerivWithinAt
              (fun s : ℝ => ccTensorBilinSymm (I := I) g (F s) x v w)
              (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g
                (tensorSectionRealizeMetric (I := I) g (F t) hδ_lt (hδ' t))
                  x v w)
              (Set.Ici 0) t) ∧
          Analysis.Parabolic.DeTurckRicci.Regularity.JointChartGramSmooth (I := I) T
            (fun t : ℝ =>
              tensorSectionRealizeMetric (I := I) g (F t) hδ_lt (hδ' t)) := by
  refine Regularity.exists_jointly_smooth_metric_solution_for_short_time (I := I) (M := M) hDim g
    (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g) ?_
  intro S δ hδ_lt hδ x v w
  simpa only [Regularity.deTurckRemainderSection] using
    Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.deTurck_rem_repr (I := I) (M := M) g g S hδ_lt hδ x v w

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Solution

end
