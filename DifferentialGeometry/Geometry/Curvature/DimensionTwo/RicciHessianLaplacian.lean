module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

theorem laplacian_eq_metricTracePair (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    ΔG g u x = metricTracePair0SAt g
      (hessianSec (leviCivitaConnection g) (leviCivitaConnection_contMDiffCovariantDerivativeLocally g) u
        u.contMDiff x) := by
  let _ : SigmaCompactSpace M := inferInstance
  have h1 : laplacian (leviCivitaConnection g) g u x = metricTracePair0SAt g
      (hessianSec (leviCivitaConnection g) (leviCivitaConnection_contMDiffCovariantDerivativeLocally g) u
        u.contMDiff x) :=
    (scalarLap_smooth (leviCivitaConnection g) (leviCivitaConnection_contMDiffCovariantDerivativeLocally g) g
      (leviCivitaConnection_isMetricCompatible g) u u.contMDiff).eq_trace
  exact (laplacian_levi_eq g u.contMDiff x).symm.trans h1

theorem inner_metricRicci_hessianSec_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    inner0S g x 2 (metricRicci g x)
        (hessianSec (leviCivitaConnection g) (leviCivitaConnection_contMDiffCovariantDerivativeLocally g) u
          u.contMDiff x) =
      metricScalarAt g x / 2 * ΔG g u x := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection g) ∞ := leviCivitaConnection_contMDiffCovariantDerivativeLocally g
  change inner0S g x 2 (metricRicci g x)
      (hessianSec (leviCivitaConnection g) hcov u u.contMDiff x) =
    metricScalarAt g x / 2 * ΔG g u x
  have htr : ΔG g u x = metricTracePair0SAt g
      (hessianSec (leviCivitaConnection g) hcov u u.contMDiff x) :=
    laplacian_eq_metricTracePair g u x
  rw [metricRicci_apply, metricRicciAt_eq_half_metricScalarAt_smul_metric_of_finrank_eq_two g hdim,
    inner0S_smul_left, htr]
  rfl

end DifferentialGeometry.Geometry

end
