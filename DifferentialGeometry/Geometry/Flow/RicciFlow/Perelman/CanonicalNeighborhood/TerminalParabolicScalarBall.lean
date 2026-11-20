module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarBallDistanceBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBoundedCurvature
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

theorem terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (start ρ : ℝ) (h : TerminalParabolicRmBallBoundAtSameTime X start ρ) :
    TerminalParabolicScalarBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hb⟩ := h
  have hpos : 0 < (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    exact mul_pos (by rw [h3]; norm_num) (Real.sqrt_pos.mpr hC)
  refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C, hpos, ?_⟩
  intro i t ht y hy
  have hzero : curvCovDeriv (I := Topology.Manifold.ThreeSpaceModel) (M := (X.term i).M) ((X.term i).S.base.metric t) 0 =
      metricRm04 (I := Topology.Manifold.ThreeSpaceModel) (M := (X.term i).M) ((X.term i).S.base.metric t) := rfl
  have hrm : normSq0S (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric t) y 4
      (metricRm04At (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric t) y) ≤ C := by
    have h0 := hb i t ht y hy
    rw [curvDerivNormSq, hzero, metricRm04_apply] at h0
    exact h0
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
    (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric t) y
  have hdim : Module.finrank ℝ (TangentSpace Topology.Manifold.ThreeSpaceModel y) = Module.finrank ℝ ThreeSpace := rfl
  rw [hdim] at hscal
  exact le_trans (le_abs_self _) (le_trans hscal
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))

theorem terminalParabolicRmBallBoundAtSameTime_iff_scalarBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (start ρ : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier) :
    TerminalParabolicRmBallBoundAtSameTime X start ρ ↔
      TerminalParabolicScalarBallBoundAtSameTime X start ρ :=
  ⟨terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime X start ρ,
    terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi start ρ hcarrier⟩

theorem finite_horn_construction_of_scalarBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ} (hkappa : 0 < kappa) (hsigma : 0 < sigma)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (hK : 0 ≤ K)
    (hscl : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicScalarBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.base.metric s).inner x v v) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth := by
  obtain ⟨e, he, hscl⟩ := hscl
  exact finite_horn_construction_of_rmBallBoundAtSameTime_and_ricciTensorBound hkappa hsigma
    hPhi hK
    ⟨e, he, fun eps hp hle X ρ hρ =>
      terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi
        (-(modelDepth eps)) ρ (fun i => (normalizedSequence_modelDepth_window X hp i).1)
        (hscl eps hp hle X ρ hρ)⟩ hric

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
