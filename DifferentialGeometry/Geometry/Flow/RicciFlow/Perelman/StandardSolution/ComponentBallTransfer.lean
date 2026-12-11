module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
public import DifferentialGeometry.Topology.Compactness.Connected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Noncollapsing
open DifferentialGeometry.Geometry.Metric
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
theorem isSolutionOn_restrict_connCompOpen
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D) (p : M) :
    IsSolutionOn (I := I) (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) p)) D := by
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (connectedComponentOpen (I := I) p) := by
    simpa using (inferInstance : IsManifold I ∞ (connectedComponentOpen (I := I) p))
  exact isSolutionOn_restrictOpen (I := I) S hS (connectedComponentOpen (I := I) p)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem rmNormSq_solutionOnRestrictOpen
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (U : Opens M)
    (t : ℝ) (x : U) :
    FlowMetricBall.rmNormSq (solutionOnRestrictOpen (I := I) S U) t x =
      FlowMetricBall.rmNormSq S t (x : M) := by
  have hsec : metricRm04 (I := I) (M := U) ((S.metric t).restrictOpen U) x =
      metricRm04 (I := I) (M := M) (S.metric t) (x : M) := by
    ext slots
    have h := RicciRestriction.metricRm04_restrictOpen_eval (I := I) (S.metric t) U x slots
    simp only [mfderiv_subtype_val_apply] at h
    exact h
  change normSq0S (I := I) (M := U) ((S.metric t).restrictOpen U) x 4
      (metricRm04 (I := I) (M := U) ((S.metric t).restrictOpen U) x) =
    normSq0S (I := I) (M := M) (S.metric t) (x : M) 4
      (metricRm04 (I := I) (M := M) (S.metric t) (x : M))
  rw [TensorInner.Tensor0S.normSq0S_restrictOpen_apply, hsec]

omit [SigmaCompactSpace M] in
theorem rmNormSq_restrict_connCompOpen
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (p : M) (t : ℝ)
    (x : connectedComponentOpen (I := I) p) :
    FlowMetricBall.rmNormSq
        (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) p)) t x =
      FlowMetricBall.rmNormSq S t (x : M) :=
  rmNormSq_solutionOnRestrictOpen S (connectedComponentOpen (I := I) p) t x

variable {S : SolutionBasic.SolutionFamily (I := I) (M := M)} {time : Analysis.TimeInterval.RealTimeInterval.FlowTime D}

def Perelman.StandardSolution.onConnectedComponent (B : FlowMetricBall S time) :
    FlowMetricBall
      (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)) time where
  center := connectedComponentPoint (I := I) B.center
  radius := B.radius
  radius_pos := B.radius_pos

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem Perelman.StandardSolution.set_subset_connCompOpen (B : FlowMetricBall S time) :
    B.set ⊆ (connectedComponentOpen (I := I) B.center : Set M) :=
  edistOf_ball_subset_connCompOpen (I := I) (S.metric (time : ℝ)) B.center B.radius

omit [SigmaCompactSpace M] in
theorem Perelman.StandardSolution.onConnectedComponent_set (B : FlowMetricBall S time) :
    (StandardSolution.onConnectedComponent B).set = (Subtype.val : connectedComponentOpen (I := I) B.center → M) ⁻¹' B.set := by
  ext x
  change riemannianEDistOf (I := I)
      ((S.metric (time : ℝ)).restrictOpen (connectedComponentOpen (I := I) B.center))
      (connectedComponentPoint (I := I) B.center) x < ENNReal.ofReal B.radius ↔
    riemannianEDistOf (I := I) (S.metric (time : ℝ)) B.center (x : M) <
      ENNReal.ofReal B.radius
  rw [edistOf_restrictOpen_connCompOpen (I := I)
    (S.metric (time : ℝ)) B.center (connectedComponentPoint (I := I) B.center) x]
  rfl

theorem Perelman.StandardSolution.onConnectedComponent_volume (B : FlowMetricBall S time) :
    (StandardSolution.onConnectedComponent B).volume = B.volume := by
  have hB : MeasurableSet B.set := by
    have hd : Continuous (fun y : M ↦
        riemannianEDistOf (I := I) (S.metric (time : ℝ)) B.center y) := by
      simpa only [riemannianEDistOf] using
        continuous_riemannianEDist (S.metric (time : ℝ)) B.center
    exact (isOpen_lt hd continuous_const).measurableSet
  change riemannianVolumeMeasure (I := I) (M := connectedComponentOpen (I := I) B.center)
      ((S.metric (time : ℝ)).restrictOpen (connectedComponentOpen (I := I) B.center))
      (StandardSolution.onConnectedComponent B).set =
    riemannianVolumeMeasure (I := I) (M := M) (S.metric (time : ℝ)) B.set
  rw [StandardSolution.onConnectedComponent_set B]
  exact DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (I := I) (S.metric (time : ℝ)) (connectedComponentOpen (I := I) B.center)
    hB (StandardSolution.set_subset_connCompOpen B)

theorem Perelman.StandardSolution.onConnectedComponent_noncollapsed_iff
    (B : FlowMetricBall S time) (kappa : ℝ) :
    (StandardSolution.onConnectedComponent B).IsKappaNoncollapsed kappa ↔ B.IsKappaNoncollapsed kappa := by
  change (0 < kappa ∧ ENNReal.ofReal kappa * ENNReal.ofReal B.radius ^ Module.finrank ℝ E ≤
      (StandardSolution.onConnectedComponent B).volume) ↔
    (0 < kappa ∧ ENNReal.ofReal kappa * ENNReal.ofReal B.radius ^ Module.finrank ℝ E ≤ B.volume)
  rw [StandardSolution.onConnectedComponent_volume B]

omit [SigmaCompactSpace M] in
theorem Perelman.StandardSolution.fixed_terminal_rm_control_onConnectedComponent
    (B : FlowMetricBall S time)
    (hslab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ x ∈ B.set,
      B.radius ^ 4 * normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ 1) :
    Icc ((time : ℝ) - (StandardSolution.onConnectedComponent B).radius ^ 2) (time : ℝ) ⊆ D.carrier ∧
      ∀ t ∈ Icc ((time : ℝ) - (StandardSolution.onConnectedComponent B).radius ^ 2) (time : ℝ),
        ∀ x ∈ (StandardSolution.onConnectedComponent B).set,
          (StandardSolution.onConnectedComponent B).radius ^ 4 * normSq0S (I := I)
            ((solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)).metric t)
            x 4
            ((solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)).rm04 t x)
            ≤ 1 := by
  refine ⟨hslab, ?_⟩
  intro t ht x hx
  have hxM : (x : M) ∈ B.set := by
    rwa [StandardSolution.onConnectedComponent_set B] at hx
  change B.radius ^ 4 * FlowMetricBall.rmNormSq
    (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)) t x ≤ 1
  rw [rmNormSq_restrict_connCompOpen]
  exact hRm t ht (x : M) hxM

end DifferentialGeometry.RicciFlow

end
