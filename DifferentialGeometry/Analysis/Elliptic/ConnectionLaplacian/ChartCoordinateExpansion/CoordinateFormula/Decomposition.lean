module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.WeightedSecondCovariantDerivative

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

noncomputable def chartInvGramPrincipalSum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (b : M) : ℝ :=
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  ∑ k : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g α b k l *
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g)).toFun
              (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g))
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k)
                (fun z : M => T₀.toSection z)) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)))

noncomputable def chartFrameCoordMatrixWeightedDoubleSum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (b : M) : ℝ :=
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g)).toFun
              (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g))
                (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                (fun z : M => T₀.toSection z)) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)))

noncomputable def chartLeibnizRemainder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (b : M) : ℝ :=
  chartFrameCoordMatrixWeightedDoubleSum (I := I) (M := M) g r s α T₀ Idx Jdx b -
    chartInvGramPrincipalSum (I := I) (M := M) g r s α T₀ Idx Jdx b

noncomputable def chartFrameTraceΓCorrection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (b : M) : ℝ :=
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  ∑ i : Fin (Module.finrank ℝ E),
    tensorChartComponentProjection (E := E) r s Idx Jdx
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
            (leviCivitaConnection (I := I) g)).toFun
          (fun z : M => T₀.toSection z) b
          ((leviCivitaConnection (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))))

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma chartInvGramPrincipal_plus_LeibnizRemainder_eq_frameWeighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (b : M) :
    chartInvGramPrincipalSum (I := I) (M := M) g r s α T₀ Idx Jdx b +
        chartLeibnizRemainder (I := I) (M := M) g r s α T₀ Idx Jdx b =
      chartFrameCoordMatrixWeightedDoubleSum (I := I) (M := M)
        g r s α T₀ Idx Jdx b := by
  unfold chartLeibnizRemainder
  exact (add_comm _ _).trans (sub_add_cancel _ _)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem chartPushed_rawConnLap_chart_α_proj_eq_chartInvGram_secondCovDeriv_plus_corrections
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
      (chartInvGramPrincipalSum (I := I) (M := M) g r s α T₀ Idx Jdx b +
        chartLeibnizRemainder (I := I) (M := M) g r s α T₀ Idx Jdx b) -
      chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b := by
  exact
    (chartPushed_rawConnLap_chart_α_proj_eq_weighted_secondCovDeriv_minus_frameTraceΓ
      (I := I) (M := M) g r s α T₀ Idx Jdx (b := b) hb).trans
      (congrArg
        (fun x : ℝ => x -
          chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b)
        (chartInvGramPrincipal_plus_LeibnizRemainder_eq_frameWeighted
          (I := I) (M := M) g r s α T₀ Idx Jdx b).symm)

end Elliptic
end Analysis
end DifferentialGeometry

end
