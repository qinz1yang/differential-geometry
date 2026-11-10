module

public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Metric.Conformal.Curvature
public import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_ConformalScalar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
theorem metricScalarAt_conformalMetric
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g F hF) x = Real.exp (-(2 * F x)) *
      (metricScalarAt g x - 2 * ((Module.finrank ℝ E : ℝ) - 1) *
        laplacian (leviCivitaConnection g) g F x -
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
          g.inner x (gradFun g F x) (gradFun g F x)) := by
  have hI : I.Boundaryless := ‹I.Boundaryless›
  have hconf : conformalMetricOfContDiff g F hF =
      DifferentialGeometry.conformalMetric g ⟨F, hF⟩ := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rfl
  rw [metricScalar_eq_scal (I := I) (M := M) (conformalMetricOfContDiff g F hF) x,
    metricScalar_eq_scal (I := I) (M := M) g x, hconf]
  simpa [normGradSqFun_def, LeviCivita_eq_leviCivitaConnection] using
    scalarCurv_conformalMetric (I := I) (M := M) g ⟨F, hF⟩ x

omit [NeZero (Module.finrank ℝ E)] in
theorem metricScalarAt_conformalMetric_three
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g F hF) x = Real.exp (-(2 * F x)) *
      (metricScalarAt g x - 4 * ΔG g ⟨F, hF⟩ x -
        2 * g.inner x (gradFun g F x) (gradFun g F x)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  rw [← laplacian_levi_eq g hF x]
  simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 from by norm_num,
    show (3 : ℝ) - 2 = 1 from by norm_num, mul_one, show (2 : ℝ) * 2 = 4 from by norm_num,
    LeviCivita_eq_leviCivitaConnection] using
      metricScalarAt_conformalMetric g F hF x

end DifferentialGeometry.Geometry.Curvature
