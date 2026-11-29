module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.LieDerivative.ChartFrame
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.SummandLipschitz
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciStructuralDifference
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.MatrixChartIdentification
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter

@[expose] public section

section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow.DeTurck.DeTurckLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckVFComp_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckVFComp (I := I) g₁ g_bg α k y -
        chartDeTurckVFComp (I := I) g₂ g_bg α k y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y) *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g_bg α a b k y) +
          chartInvGramOnE (I := I) g₂ α a b y *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g₂ α a b k y)) := by
  classical
  rw [chartDeTurckVFComp_def, chartDeTurckVFComp_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_chartDeTurckVFComp_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k) y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y) *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g_bg α a b k y) +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g₂ α a b k y) +
          ((chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y) *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y) +
            chartInvGramOnE (I := I) g₂ α a b y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k) y))) := by
  classical
  rw [DifferentialGeometry.Geometry.Connection.partialDeriv_chartRaisedConnectionDifference_eq (I := I) g₁ g_bg α m k hy,
    DifferentialGeometry.Geometry.Connection.partialDeriv_chartRaisedConnectionDifference_eq (I := I) g₂ g_bg α m k hy,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartLieDeTurckCompAdvectionTerm_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g₁ g_bg α k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y) -
      (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g₂ g_bg α k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        ((chartDeTurckVFComp (I := I) g₁ g_bg α k y -
              chartDeTurckVFComp (I := I) g₂ g_bg α k y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y +
          chartDeTurckVFComp (I := I) g₂ g_bg α k y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartLieDeTurckCompIDerivTerm_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₂ α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        ((chartGramOnE (I := I) g₁ α k j y - chartGramOnE (I := I) g₂ α k j y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
          chartGramOnE (I := I) g₂ α k j y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartLieDeTurckCompJDerivTerm_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₂ α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        ((chartGramOnE (I := I) g₁ α i k y - chartGramOnE (I := I) g₂ α i k y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
          chartGramOnE (I := I) g₂ α i k y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem chartLieDeTurckComp_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartLieDeTurckComp (I := I) g₁ g_bg α i j y -
        chartLieDeTurckComp (I := I) g₂ g_bg α i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          ((chartDeTurckVFComp (I := I) g₁ g_bg α k y -
                chartDeTurckVFComp (I := I) g₂ g_bg α k y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y +
            chartDeTurckVFComp (I := I) g₂ g_bg α k y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y))) +
        (∑ k : Fin (Module.finrank ℝ E),
            ((chartGramOnE (I := I) g₁ α k j y - chartGramOnE (I := I) g₂ α k j y) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
              chartGramOnE (I := I) g₂ α k j y *
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))) +
          (∑ k : Fin (Module.finrank ℝ E),
            ((chartGramOnE (I := I) g₁ α i k y - chartGramOnE (I := I) g₂ α i k y) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
              chartGramOnE (I := I) g₂ α i k y *
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))) := by
  classical
  rw [chartLieDeTurckComp_def, chartLieDeTurckComp_def]
  rw [show ((∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y) +
            (∑ k, chartGramOnE (I := I) g₁ α k j y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) +
            (∑ k, chartGramOnE (I := I) g₁ α i k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)) -
          ((∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y) +
            (∑ k, chartGramOnE (I := I) g₂ α k j y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y) +
            (∑ k, chartGramOnE (I := I) g₂ α i k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) =
        ((∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y) -
            (∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y)) +
          (((∑ k, chartGramOnE (I := I) g₁ α k j y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
              (∑ k, chartGramOnE (I := I) g₂ α k j y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) +
            ((∑ k, chartGramOnE (I := I) g₁ α i k y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
              (∑ k, chartGramOnE (I := I) g₂ α i k y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))) from by
        ring]
  rw [chartLieDeTurckCompAdvectionTerm_sub_eq (I := I) g₁ g₂ g_bg α i j y,
    chartLieDeTurckCompIDerivTerm_sub_eq (I := I) g₁ g₂ g_bg α i j y,
    chartLieDeTurckCompJDerivTerm_sub_eq (I := I) g₁ g₂ g_bg α i j y]
  ring

end DeTurckCoefficients
end Spectral
end Analysis
end DifferentialGeometry

end
end

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.DeTurck.DeTurckLinearization

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

def chartDeTurckRicciRHS (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  -2 * chartRicciTensor (I := I) g α i k y +
    chartLieDeTurckComp (I := I) g g_bg α i k y

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartDeTurckRicciRHS_def (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckRicciRHS (I := I) g g_bg α i k y =
      -2 * chartRicciTensor (I := I) g α i k y +
        chartLieDeTurckComp (I := I) g g_bg α i k y := rfl

end NormedSpaceModel

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_chartBasisVecFiber_eq_chartDeTurckRicciRHS
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet (I := I) α) :
    DifferentialGeometry.RicciFlow.deTurckRicciRHS (I := I) g_bg g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
      chartDeTurckRicciRHS (I := I) g g_bg α i k (extChartAt I α x) := by
  classical
  rw [DifferentialGeometry.RicciFlow.deTurckRicciRHS_apply]
  rw [DifferentialGeometry.Geometry.Connection.ricciTensor_chartBasisVec_alpha_eq
      (I := I) g α i k hx]
  rw [← DifferentialGeometry.RicciFlow.DeTurck.chartLieDerivMetricMatrix_eq_lieDerivMetric_chartBasis
      (I := I) g (DifferentialGeometry.RicciFlow.DeTurck.deTurckVF (I := I) g g_bg) α i k x hx]
  rw [chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp (I := I) g g_bg α i k hx]
  rw [chartDeTurckRicciRHS_def]

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckRicciRHS_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckRicciRHS (I := I) g₁ g_bg α i k y -
        chartDeTurckRicciRHS (I := I) g₂ g_bg α i k y =
      -2 *
          ((∑ j : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₁ α i k j) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₂ α i k j) y) -
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₁ α i j j) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₂ α i j j) y))) +
            (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
              (((chartChristoffel (I := I) g₁ α j m j y -
                      chartChristoffel (I := I) g₂ α j m j y) *
                    chartChristoffel (I := I) g₁ α i k m y +
                  chartChristoffel (I := I) g₂ α j m j y *
                    (chartChristoffel (I := I) g₁ α i k m y -
                      chartChristoffel (I := I) g₂ α i k m y)) -
                ((chartChristoffel (I := I) g₁ α k m j y -
                      chartChristoffel (I := I) g₂ α k m j y) *
                    chartChristoffel (I := I) g₁ α i j m y +
                  chartChristoffel (I := I) g₂ α k m j y *
                    (chartChristoffel (I := I) g₁ α i j m y -
                      chartChristoffel (I := I) g₂ α i j m y))))) +
        ((∑ kk : Fin (Module.finrank ℝ E),
            ((chartDeTurckVFComp (I := I) g₁ g_bg α kk y -
                  chartDeTurckVFComp (I := I) g₂ g_bg α kk y) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y +
              chartDeTurckVFComp (I := I) g₂ g_bg α kk y *
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₂ α i k) y))) +
          (∑ kk : Fin (Module.finrank ℝ E),
              ((chartGramOnE (I := I) g₁ α kk k y - chartGramOnE (I := I) g₂ α kk k y) *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                chartGramOnE (I := I) g₂ α kk k y *
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α kk) y))) +
            (∑ kk : Fin (Module.finrank ℝ E),
              ((chartGramOnE (I := I) g₁ α i kk y - chartGramOnE (I := I) g₂ α i kk y) *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                chartGramOnE (I := I) g₂ α i kk y *
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₂ g_bg α kk) y)))) := by
  classical
  rw [chartDeTurckRicciRHS_def, chartDeTurckRicciRHS_def]
  rw [show -2 * chartRicciTensor (I := I) g₁ α i k y +
            chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
          (-2 * chartRicciTensor (I := I) g₂ α i k y +
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) =
        -2 * (chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y) +
          (chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) from by ring]
  rw [chartRicciTensor_sub_eq_christoffelDiff (I := I) g₁ g₂ α i k y,
    chartLieDeTurckComp_sub_eq (I := I) g₁ g₂ g_bg α i k y]

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckRicciRHS_sub_eq_principalSymbol_add_lowerOrder
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckRicciRHS (I := I) g₁ g_bg α i k y -
        chartDeTurckRicciRHS (I := I) g₂ g_bg α i k y =
      -2 * ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y +
        (-2 *
            (chartRicciDiffFirstOrderRemainder (I := I) g₁ g₂ α i k y +
              (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
                chartRicciFirstOrderTerm (I := I) g₂ α i k y)) +
          ((∑ kk : Fin (Module.finrank ℝ E),
              ((chartDeTurckVFComp (I := I) g₁ g_bg α kk y -
                    chartDeTurckVFComp (I := I) g₂ g_bg α kk y) *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y +
                chartDeTurckVFComp (I := I) g₂ g_bg α kk y *
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₂ α i k) y))) +
            (∑ kk : Fin (Module.finrank ℝ E),
                ((chartGramOnE (I := I) g₁ α kk k y - chartGramOnE (I := I) g₂ α kk k y) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                  chartGramOnE (I := I) g₂ α kk k y *
                    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α kk) y))) +
              (∑ kk : Fin (Module.finrank ℝ E),
                ((chartGramOnE (I := I) g₁ α i kk y - chartGramOnE (I := I) g₂ α i kk y) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                  chartGramOnE (I := I) g₂ α i kk y *
                    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₂ g_bg α kk)
                        y))))) := by
  classical
  rw [chartDeTurckRicciRHS_def, chartDeTurckRicciRHS_def]
  rw [show -2 * chartRicciTensor (I := I) g₁ α i k y +
            chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
          (-2 * chartRicciTensor (I := I) g₂ α i k y +
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) =
        -2 * (chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y) +
          (chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) from by ring]
  rw [chartRicciTensor_sub_eq_principalSymbol_add_lowerOrder (I := I) g₁ g₂ α i k y,
    chartLieDeTurckComp_sub_eq (I := I) g₁ g₂ g_bg α i k y]
  ring

end InnerProductSpaceModel

end DeTurckCoefficients
end Spectral
end Analysis
end DifferentialGeometry

end
