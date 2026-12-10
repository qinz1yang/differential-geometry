module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.TimeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Restriction

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Metric.TimeContinuity

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem metricCovDeriv_hasDerivAt_of_local_solution
    (g : ℝ → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U))
    (hS : IsSolutionOn (I := I) S D)
    (hmet : ∀ t : ℝ, S.metric t = (g t).restrictOpen (I := I) U)
    (p : ℕ) {t : ℝ} (ht : t ∈ D.regular) (x : U)
    (slots : Fin (p + 2) → TangentSpace I x) :
    HasDerivAt
      (fun r : ℝ => metricCovDeriv (I := I) (g r) gRef p (x : M) slots)
      (((-2 : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (I := I) (fun _ r => g r) gRef p 0 t (x : M))
        slots) t := by
  have hswap := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionTowerSwap_regularity (I := I) (gRef.restrictOpen (I := I) U)
    S hS p (fun {_r} hr => D.regular_isOpen.mem_nhds hr)
  have h := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionTower_hasDerivAt (I := I) (gRef.restrictOpen (I := I) U)
    S hS p hswap p le_rfl t ht x slots
  have hfun :
      (fun r : ℝ => covDerivOfField (I := I) (gRef.restrictOpen (I := I) U)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionMetricField (I := I) S r) p x slots) =
      (fun r : ℝ => metricCovDeriv (I := I) (g r) gRef p (x : M) slots) := by
    funext r
    simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionMetricField, hmet r]
    exact DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricCovDeriv_restrictOpen_apply (I := I) (g r) gRef U p x slots
  have hsec :
      covDerivOfField (I := I) (gRef.restrictOpen (I := I) U)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionRicField (I := I) S t) p x slots =
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (I := I) (fun _ r => g r) gRef p 0 t (x : M) slots := by
    simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionRicField, hmet t]
    have hr := covDerivOfField_restrictOpen (I := I) gRef U
      (CovariantDerivative.ricciSection (I := I)
        (leviCivitaConnection (I := I) ((g t).restrictOpen (I := I) U))
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I)
          ((g t).restrictOpen (I := I) U)))
      (CovariantDerivative.ricciSection (I := I)
        (leviCivitaConnection (I := I) (g t))
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I)
          (g t)))
      (ricciSection_restrictOpen (I := I) (g t) U) p x slots
    exact hr.trans (by rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.covDerivOfField_eq_iterCov]; rfl)
  have hval :
      covDerivOfField (I := I) (gRef.restrictOpen (I := I) U)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionEvolutionField (I := I) S t) p x slots =
      ((-2 : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (I := I) (fun _ r => g r) gRef p 0 t (x : M))
        slots := by
    simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionEvolutionField, covDerivOfField_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply]
    exact congrArg (fun z : ℝ => (-2 : ℝ) * z) hsec
  rw [hfun, hval] at h
  exact h

end DifferentialGeometry.RicciFlow.Compactness.Metric.TimeContinuity
