module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalFromJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

structure ParabolicCurvatureBoundsAtBase {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop where
  exists_window : ∀ rho : ℝ, 0 < rho → ∃ start curvature radius : ℝ,
    start < 0 ∧ 0 < curvature ∧ 0 < radius ∧
    (∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier) ∧
    (∀ i, Set.Ico start 0 ⊆ (X.interval i).regular) ∧
    (∀ i, IsCompact {y : (X.term i).M |
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / Real.sqrt curvature)}) ∧
    (∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / Real.sqrt curvature) →
      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ curvature ^ 2) ∧
    (∀ i, ∀ y : (X.term i).M,
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ rho →
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / (2 * Real.sqrt curvature)))

theorem boundedAtDistance_of_parabolicCurvatureBounds {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (h : ParabolicCurvatureBoundsAtBase X) :
    BoundedAtDistance X := by
  intro rho hrho
  obtain ⟨start, curvature, radius, hstart, hK, hR, hcarrier, hregular, hball, hcurv, hcover⟩ :=
    h.exists_window rho hrho
  refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (curvature ^ 2), fun i y hy => ?_⟩
  have hrm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y) ≤ curvature ^ 2 := by
    have hpos : 0 < Real.sqrt curvature := Real.sqrt_pos.mpr hK
    have hle : radius / (2 * Real.sqrt curvature) ≤ radius / Real.sqrt curvature :=
      div_le_div_of_nonneg_left hR.le hpos (by linarith only [hpos])
    have hcover' : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start)
        (X.term i).basepoint y ≤ ENNReal.ofReal (radius / Real.sqrt curvature) :=
      (hcover i y hy).trans (ENNReal.ofReal_le_ofReal hle)
    have hz := hcurv i 0 ⟨hstart.le, le_rfl⟩ y hcover'
    exact hz
  have hscalar := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M) ((X.term i).S.metric 0) y
  calc metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y
      ≤ |metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y| := le_abs_self _
    _ ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
            (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y)) := hscalar
    _ ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (curvature ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (sq_nonneg _)

theorem terminalDerivativeBounds_of_parabolicCurvatureBounds {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (h : ParabolicCurvatureBoundsAtBase X) :
    TerminalDerivativeBounds X := by
  intro rho hrho m
  obtain ⟨start, curvature, radius, hstart, hK, hR, hcarrier, hregular,
    hball, hcurv, hcover⟩ := h.exists_window rho hrho
  refine ⟨shiLocalUniformBound (Module.finrank ℝ ThreeSpace) m (curvature * (0 - start))
    radius * curvature / Real.sqrt (0 - start) ^ m, ?_⟩
  intro i y hy
  have hdim : 2 ≤ Module.finrank ℝ ThreeSpace := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    norm_num
  have ht : (0 : ℝ) ∈ Set.Ioc start 0 := ⟨hstart, le_rfl⟩
  exact Estimates.Shi.Derivatives.shi_local_curvDerivNorm_terminal_of_solution_jets (X.term i).S
    (X.term i).isSolution hdim hstart hK hR (hcarrier i) (hregular i) (X.term i).basepoint
    (hball i) (hcurv i) m 0 ht y (hcover i y hy)

theorem bounded_curvature_at_distance_of_parabolicCurvatureBounds {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) (h : ParabolicCurvatureBoundsAtBase X) :
    BoundedAtDistance X ∧ TerminalDerivativeBounds X :=
  ⟨boundedAtDistance_of_parabolicCurvatureBounds X h,
    terminalDerivativeBounds_of_parabolicCurvatureBounds X h⟩

theorem normalizedSequence_modelDepth_window {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (heps : 0 < eps) :
    ∀ i : ℕ, Set.Icc (-modelDepth eps) 0 ⊆ (X.interval i).carrier ∧
      Set.Ico (-modelDepth eps) 0 ⊆ (X.interval i).regular := by
  have hm : 0 < modelDepth eps := by
    simp only [modelDepth]
    exact inv_pos.mpr heps
  intro i
  have hd : modelDepth eps ≤ X.depth i := X.depth_buffer i
  have hpos : 0 < X.depth i := lt_of_lt_of_le hm hd
  constructor
  · rw [X.carrier_eq i]
    intro t ht
    exact ⟨by linarith [ht.1, hd, hpos], ht.2⟩
  · rw [X.regular_eq i]
    intro t ht
    exact ⟨by linarith [ht.1, hd, hpos], ht.2⟩

def TerminalParabolicCurvatureControl {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∃ curvature radius : ℝ, 0 < curvature ∧ 0 < radius ∧
    (∀ i, IsCompact {y : (X.term i).M |
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / Real.sqrt curvature)}) ∧
    (∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / Real.sqrt curvature) →
      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ curvature ^ 2) ∧
    (∀ i, ∀ y : (X.term i).M,
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ rho →
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric start) (X.term i).basepoint y ≤
        ENNReal.ofReal (radius / (2 * Real.sqrt curvature)))

theorem parabolicCurvatureBoundsAtBase_of_terminalParabolicCurvatureControl
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (heps : 0 < eps) (h : TerminalParabolicCurvatureControl X (-(modelDepth eps))) :
    ParabolicCurvatureBoundsAtBase X := by
  have hm : 0 < modelDepth eps := by
    simp only [modelDepth]
    exact inv_pos.mpr heps
  refine ⟨fun rho hrho => ?_⟩
  obtain ⟨curvature, radius, hK, hR, hball, hcurv, hcover⟩ := h rho hrho
  exact ⟨-(modelDepth eps), curvature, radius, by linarith, hK, hR,
    fun i => (normalizedSequence_modelDepth_window X heps i).1,
    fun i => (normalizedSequence_modelDepth_window X heps i).2,
    hball, hcurv, hcover⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
