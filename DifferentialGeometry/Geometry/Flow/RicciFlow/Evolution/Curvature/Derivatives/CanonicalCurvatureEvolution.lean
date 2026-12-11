module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.SolutionResidual
public import DifferentialGeometry.Geometry.TensorField.Coordinates.CoordinateBasis

public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [BoundarylessManifold I M]

theorem hasDerivWithinAt_curvature_canonical_residual {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) :
    HasDerivWithinAt (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x)
      (metricTraceFirstTwo0STensor (S.metric (t : ℝ))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) + rmResidualField S t k x)
      D.carrier (t : ℝ) := by
  classical
  let g := S.metric (t : ℝ)
  let frame := smoothOrthoFrame (I := I) g x
  let U := smoothOrthoOpen (I := I) (M := M) x
  have hU : IsOpen U := smoothOrthoOpen_open (I := I) (M := M) x
  have hx : x ∈ U := mem_smoothOrthoOpen (I := I) (M := M) x
  have hframe : IsLocalFrameOn I E ∞ frame U := smoothOrtho_local (I := I) g x
  have horthU (y : M) (hy : y ∈ U) (i j : Fin (Module.finrank ℝ E)) :
      g.inner y (frame i y) (frame j y) = if i = j then (1 : ℝ) else 0 :=
    smoothOrthoFrame_orthonormal (I := I) g x (interior_subset hy) i j
  obtain ⟨hf, baseDt, chrDt, hrm, hchr, hchrId, hswap⟩ :=
    towerDataAt S hS t frame hframe hU horthU
  have hevol : ∀ j : ℕ, ∀ (y : M) (hy : y ∈ U) (m : Fin (4 + j) → Fin (Module.finrank ℝ E)),
      HasDerivWithinAt
        (fun r => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r j y) (fun i => frame i y) m)
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent
          (metricTrace0S2TensorInBasis (hf.toBasisAt hy) identityInvMetric
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (j + 2) y) + rmResidualField S t j y)
          (fun i => frame i y) m) D.carrier (t : ℝ) := by
    intro j
    induction j with
    | zero =>
        intro y hy m
        have ho (i j : Fin (Module.finrank ℝ E)) :
            g.inner y ((hf.toBasisAt hy) i) ((hf.toBasisAt hy) j) =
              if i = j then (1 : ℝ) else 0 := by
          rw [hf.toBasisAt_coe hy i, hf.toBasisAt_coe hy j]
          exact horthU y hy i j
        simpa only [rmResidualField, hf.toBasisAt_coe hy] using
          (e0Residual S hS t (Idx := Fin (Module.finrank ℝ E))).2 y (hf.toBasisAt hy) ho m
    | succ j ih =>
        intro y hy m
        simpa only [rmResidualField] using
          (resStarNext_spec S j t frame hf hU horthU baseDt chrDt hrm hchr hchrId hswap
            (rmResidualField S t j) (rmResidualField_cost S hS t j) ih).2 y hy m
  let basis := hf.toBasisAt hx
  have horth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    simpa only [basis, hf.toBasisAt_coe hx] using horthU x hx i j
  let L := metricTrace0S2TensorInBasis basis identityInvMetric
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x)
  have hd : HasDerivWithinAt (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x)
      (L + rmResidualField S t k x) D.carrier (t : ℝ) := by
    apply DifferentialGeometry.Geometry.TensorField.Coordinates.hasDerivWithinAt_of_forall_component0S_hasDerivWithinAt basis
    intro m
    have hh := hevol k x hx m
    simp only [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent, L, basis, hf.toBasisAt_coe hx] at hh ⊢
    convert hh using 1
  have hL : metricTraceFirstTwo0STensor g (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) = L := by
    apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext (4 + k) x
    intro v
    rw [metricTraceFirstTwo0STensor_apply, metricTrace0S2TensorInBasis_apply]
    exact metricTraceFirstTwo0SAt_eq_sum_basis g basis identityInvMetric
      (metricInverseInBasis_identity_of_orthonormal g basis horth) _ v
  exact hd.congr_deriv (congrArg (fun V : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + k) I x =>
    V + rmResidualField S t k x) hL.symm)

end DifferentialGeometry.RicciFlow
