module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CurvatureEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDirectionCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornEndGeometryDepth
public import DifferentialGeometry.Geometry.Geodesic.Completion
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBounds
public import DifferentialGeometry.Topology.Exhaustion
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

noncomputable section
open scoped Topology _root_.Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
open DifferentialGeometry.Topology.Homotopy.LoopModel

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

attribute [local instance] DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ambientMetric
attribute [local instance] DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

structure _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ScaleCurvatureUpperBound {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ) : Prop where
  upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in Filter.atTop,
    metricScalarAt g (ray.point (d i)) * d i ^ 2 ≤ C

structure RealizedFiniteHorn (X : Compactness.Foundations.FlowSequence.{u}) where
  space : Type u
  [metricSpace : MetricSpace space]
  [charted : ChartedSpace ThreeSpace space]
  [smooth : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ space]
  [sigmaCompact : SigmaCompactSpace space]
  metric : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space
  horn : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn metric
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  maps : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space (X.term (subseq i)).M ∞
  exhaustion : DifferentialGeometry.Topology.ExhaustsByOpen (fun i => (maps i).source)
  convergence : ∀ K : Set space, IsCompact K → ∀ m : ℕ, ∀ eta : ℝ, 0 < eta →
    ∀ᶠ i in Filter.atTop, K ⊆ (maps i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => metric)
        (fun _ => (X.term (subseq i)).S.metric 0) (maps i) K {0} m eta)
  radii : ℕ → ℝ
  radii_mem : ∀ i, radii i ∈ Set.Ioc 0 horn.axial.length
  radii_zero : Filter.Tendsto radii Filter.atTop (nhds 0)
  directionNet : ScaleDirectionNet metric horn
  separatedRays : ScaleSeparatedEndRays metric horn
  coneRealization : ∀ (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles horn) (ray : Geometry.EndRay horn.endpoint) (d : ℕ → ℝ),
    (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
    DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ConeDistanceRealization horn angles d
  depth_ok : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornDepthThreshold.{u} ≤ horn.collarDepth
  curvatureUpper : ScaleCurvatureUpperBound horn horn.axial radii

theorem finiteControlledRadius_false_of_boundedAtDistance {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (hb : BoundedAtDistance X)
    (hradius : FiniteControlledRadius X) : False := by
  obtain ⟨C, hC⟩ := hb (2 * hradius.radius) (by linarith [hradius.radius_pos])
  have hcurve : Filter.Tendsto
      (fun i => metricScalarAt ((X.term i).S.metric 0) (hradius.points i))
      Filter.atTop Filter.atTop := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hradius.curvature_limit
  have hlarge : ∀ᶠ i in Filter.atTop,
      C < metricScalarAt ((X.term i).S.metric 0) (hradius.points i) :=
    hcurve.eventually_gt_atTop C
  have hsmall : ∀ᶠ i in Filter.atTop,
      metricScalarAt ((X.term i).S.metric 0) (hradius.points i) ≤ C := by
    filter_upwards [hradius.distance_limit.eventually
      (eventually_lt_nhds (show hradius.radius < 2 * hradius.radius by
        linarith [hradius.radius_pos]))]
      with i hi
    exact hC i (hradius.points i) hi.le
  obtain ⟨i, hi₁, hi₂⟩ := (hlarge.and hsmall).exists
  exact absurd hi₁ (not_lt.mpr hi₂)

def TerminalParabolicCurvatureBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∃ curvature radius : ℝ, 0 < curvature ∧ 0 < radius ∧
    (∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / Real.sqrt curvature) →
      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ curvature ^ 2) ∧
    (∀ i, ∀ y : (X.term i).M,
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ rho →
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / (2 * Real.sqrt curvature)))

theorem terminalParabolicCurvatureControl_of_bound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (heps : 0 < eps) (h : TerminalParabolicCurvatureBound X (-(modelDepth eps))) :
    TerminalParabolicCurvatureControl X (-(modelDepth eps)) := by
  intro rho hrho
  obtain ⟨curvature, radius, hK, hR, hcurv, hcover⟩ := h rho hrho
  refine ⟨curvature, radius, hK, hR, ?_, hcurv, hcover⟩
  intro i
  have hm0 : 0 < modelDepth eps := by
    simp only [modelDepth]
    exact inv_pos.mpr heps
  have hm : -(modelDepth eps) ∈ (X.interval i).carrier :=
    (normalizedSequence_modelDepth_window X heps i).1 ⟨le_rfl, neg_nonpos.mpr hm0.le⟩
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term i).S.metric (-(modelDepth eps))) :=
    ⟨X.complete i (-(modelDepth eps)) hm⟩
  exact hcomplete.closedEBall_isCompact (X.term i).basepoint (radius / Real.sqrt curvature)

def TerminalParabolicRmBallBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
    riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
      ENNReal.ofReal ρ →
    CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ C

def TerminalParabolicBallNesting {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start rho ρ : ℝ) : Prop :=
  ∀ i, ∀ y : (X.term i).M,
    DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ rho →
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal ρ

theorem terminalParabolicCurvatureBound_iff_scale_windows
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (start : ℝ) :
    TerminalParabolicCurvatureBound X start ↔
      ∀ rho : ℝ, 0 < rho → ∃ ρ : ℝ, 0 < ρ ∧
        TerminalParabolicRmBallBound X start (2 * ρ) ∧
        TerminalParabolicBallNesting X start rho ρ := by
  constructor
  · intro h rho hrho
    obtain ⟨curvature, radius, hK, hR, hbound, hnest⟩ := h rho hrho
    refine ⟨radius / (2 * Real.sqrt curvature),
      div_pos hR (mul_pos zero_lt_two (Real.sqrt_pos.mpr hK)), ?_, ?_⟩
    · refine ⟨curvature ^ 2, sq_pos_of_pos hK, fun i t ht y hy => ?_⟩
      have hne : Real.sqrt curvature ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
      have hrad : 2 * (radius / (2 * Real.sqrt curvature)) = radius / Real.sqrt curvature := by
        apply (eq_div_iff hne).2
        calc
          2 * (radius / (2 * Real.sqrt curvature)) * Real.sqrt curvature =
              (radius / (2 * Real.sqrt curvature)) * (2 * Real.sqrt curvature) := by ring
          _ = radius := div_mul_cancel₀ radius (mul_ne_zero (ne_of_gt zero_lt_two) hne)
      rw [hrad] at hy
      exact hbound i t ht y hy
    · exact fun i y hy => hnest i y hy
  · intro h rho hrho
    obtain ⟨ρ, hρ, ⟨C, hC, hbound⟩, hnest⟩ := h rho hrho
    refine ⟨Real.sqrt C, 2 * ρ * Real.sqrt (Real.sqrt C),
      Real.sqrt_pos.mpr hC,
      mul_pos (mul_pos zero_lt_two hρ) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hC)), ?_, ?_⟩
    · intro i t ht y hy
      have hne : Real.sqrt (Real.sqrt C) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hC))
      have hrad : 2 * ρ * Real.sqrt (Real.sqrt C) / Real.sqrt (Real.sqrt C) = 2 * ρ := by
        exact mul_div_cancel_right₀ (2 * ρ) hne
      rw [hrad] at hy
      simpa only [Real.sq_sqrt hC.le] using hbound i t ht y hy
    · intro i y hy
      have hne : Real.sqrt (Real.sqrt C) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hC))
      have hrad : 2 * ρ * Real.sqrt (Real.sqrt C) / (2 * Real.sqrt (Real.sqrt C)) = ρ := by
        apply (div_eq_iff (mul_ne_zero (ne_of_gt zero_lt_two) hne)).2
        ring
      rw [hrad]
      exact hnest i y hy

theorem terminalParabolicCurvatureBound_of_scale_windows
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (start : ℝ)
    (hrm : ∀ ρ : ℝ, 0 < ρ → TerminalParabolicRmBallBound X start ρ)
    (hnest : ∀ rho : ℝ, 0 < rho → ∃ ρ : ℝ, 0 < ρ ∧
      TerminalParabolicBallNesting X start rho ρ) :
    TerminalParabolicCurvatureBound X start :=
  (terminalParabolicCurvatureBound_iff_scale_windows X start).mpr fun rho hrho => by
    obtain ⟨ρ, hρ, hnest'⟩ := hnest rho hrho
    exact ⟨ρ, hρ, hrm (2 * ρ) (mul_pos zero_lt_two hρ), hnest'⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
