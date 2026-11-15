module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicRmBallWindow
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem boundedAtDistance_of_terminalParabolicRmBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {start : ℝ} (hstart : start ≤ 0)
    (h : ∀ ρ : ℝ, 0 < ρ → TerminalParabolicRmBallBoundAtSameTime X start ρ) :
    BoundedAtDistance X :=
  boundedAtDistance_of_terminalRmBallBound X fun ρ hρ => by
    obtain ⟨C, hC, hb⟩ := h ρ hρ
    refine ⟨C, hC, fun i t ht y hy => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact hb i 0 ⟨hstart, le_rfl⟩ y hy

theorem bounded_curvature_at_distance_of_terminalRmBallBoundAtSameTimeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalRmBallBoundAtSameTimeShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, BoundedAtDistance X := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, he, ?_⟩
  intro eps hp hle X
  refine boundedAtDistance_of_terminalParabolicRmBallBoundAtSameTime X ?_ (hb eps hp hle X)
  have hm : 0 < modelDepth eps := by
    simp only [modelDepth]
    exact inv_pos.mpr hp
  linarith

theorem bounded_curvature_at_distance_of_terminalParabolicRmBallWindowShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalParabolicRmBallWindowShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X :=
  bounded_curvature_at_distance_of_terminalDerivativeBoundShell
    (terminalDerivativeBoundShell_of_terminalParabolicRmBallWindowShell h)

theorem
 bounded_curvature_at_distance_of_terminalRmBallBoundAtSameTimeShell_and_uniformRicciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : TerminalRmBallBoundAtSameTimeShell.{u} kappa sigma Phi)
    (hric : UniformRicciTensorBound.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X :=
  bounded_curvature_at_distance_of_terminalDerivativeBoundShell
    (terminalDerivativeBoundShell_of_terminalRmBallBoundAtSameTimeShell_and_uniformRicciTensorBound
      hrm hric)

theorem terminalDerivativeBoundShell_of_boundedAtDistance_and_terminalDerivativeBounds
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X => (hb eps hp hle X).2⟩

theorem bounded_curvature_at_distance_of_parabolic_scalar_ball_and_ricci_bounds
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscl : TerminalScalarBallBoundAtSameTimeShell.{u} kappa sigma Phi)
    (hric : UniformRicciTensorBound.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X := by
  obtain ⟨K, hK, hric⟩ := hric
  exact bounded_curvature_at_distance_of_scalarBallBoundAtSameTime_and_ricciTensorBound
    hPhi hK hscl hric

theorem boundedAtDistance_and_terminalDerivativeBounds_iff_terminalDerivativeBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    (∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X) ↔
    TerminalDerivativeBoundShell.{u} kappa sigma Phi :=
  ⟨terminalDerivativeBoundShell_of_boundedAtDistance_and_terminalDerivativeBounds,
    bounded_curvature_at_distance_of_terminalDerivativeBoundShell⟩

theorem _root_.DifferentialGeometry.Geometry.Curvature.standardRmNormSq3_roundCylinder_scalar_one :
    standardRmNormSq3 (standardRmDiag3 (1 / 2) (1 / 2) 0) = 1 := by
  rw [standardRmNormSq3_diag]
  norm_num [rmSecNormSq3, sec12Ric3, sec13Ric3, sec23Ric3]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
