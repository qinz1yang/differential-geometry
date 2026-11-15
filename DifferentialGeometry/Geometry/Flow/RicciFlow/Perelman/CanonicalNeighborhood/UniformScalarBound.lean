module

public import DifferentialGeometry.Analysis.Pinching.Rescale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalDerivativeBoundReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NoControlledRadiusShell
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem pointedFlowRmNormSqBounded_of_scalarBounded_and_pinching
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) {C : ℝ}
    (hscal : PointedFlowScalarBounded (X.term i) C) (hQ : 1 ≤ X.scale i) :
    PointedFlowRmNormSqBounded (X.term i)
      ((2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2) := by
  intro t ht y
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hquarter : 4 * (max C 1 / 4) = max C 1 := by ring
  have hP : 0 < max C 1 / 4 := by positivity
  have hub : (X.term i).S.scalar t y ≤ 4 * (max C 1 / 4) := by
    rw [hquarter]
    exact le_trans (hscal t ht y).2 (le_max_left C 1)
  have hbridge : RmNormBoundOn (I := Topology.Manifold.ThreeSpaceModel) (X.term i).S (2 * Real.sqrt 3) :=
    fun t' w' basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (I := Topology.Manifold.ThreeSpaceModel) (X.term i).S t' w'
        basis horth ha
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := Topology.Manifold.ThreeSpaceModel) (by positivity) hbridge
    (hPhi.rescale (X.scale_pos i)) (X.pinching i) hdim ht y hP hub
  have hfour := DifferentialGeometry.Analysis.rescalePinchingFunction_le_phi_one_mul_max hPhi hQ (C := C)
    (u := 4 * (max C 1 / 4)) (by rw [hquarter])
  have hzero := DifferentialGeometry.Analysis.rescalePinchingFunction_le_phi_one_mul_max hPhi hQ (C := C) (u := 0)
    (show (0 : ℝ) ≤ max C 1 from le_trans zero_le_one (le_max_right C 1))
  have hle : 2 * (2 * Real.sqrt 3) *
      (max C 1 / 4 + DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi (4 * (max C 1 / 4)) +
        DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0) ≤
      2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1)) := by
    have hsqrt3 : (0 : ℝ) ≤ 2 * Real.sqrt 3 := by positivity
    have hK : (0 : ℝ) ≤ Phi 1 * max C 1 :=
      le_of_lt (mul_pos (hPhi.pos 1) (lt_of_lt_of_le zero_lt_one (le_max_right C 1)))
    nlinarith [hfour, hzero, hsqrt3, hK]
  have hsqrt : Real.sqrt (FlowMetricBall.rmNormSq (I := Topology.Manifold.ThreeSpaceModel) (X.term i).S t y) ≤
      2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1)) :=
    le_trans hrm hle
  have hnonneg : 0 ≤ FlowMetricBall.rmNormSq (I := Topology.Manifold.ThreeSpaceModel) (X.term i).S t y :=
    Tensor0SBundle.normSq0S_nonneg (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric t) y 4
      (metricRm04At (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric t) y)
  have hsq : FlowMetricBall.rmNormSq (I := Topology.Manifold.ThreeSpaceModel) (X.term i).S t y ≤
      (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := by
    rw [← Real.sq_sqrt hnonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  calc (X.term i).rmNormSq t y
      = curvDerivNormSq (I := Topology.Manifold.ThreeSpaceModel) 0 ((X.term i).S.base.metric t) y :=
        rmNormSq_eq_curvDerivNormSq X i t y
    _ = FlowMetricBall.rmNormSq (I := Topology.Manifold.ThreeSpaceModel) (X.term i).S t y := rfl
    _ ≤ (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := hsq

theorem uniformRmNormSqBound_of_uniformScalarBound_and_pinching
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {C : ℝ}
    (hscal : ∀ i : ℕ, PointedFlowScalarBounded (X.term i) C) :
    UniformRmNormSqBound X :=
  uniformRmNormSqBound_of_eventually X
    ((X.scale_tendsto.eventually (Filter.eventually_ge_atTop (1 : ℝ))).mono fun i hi =>
      pointedFlowRmNormSqBounded_of_scalarBounded_and_pinching hPhi X i (hscal i) hi)

abbrev UniformScalarBoundShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∃ C : ℝ, 0 < C ∧
    ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ i : ℕ,
        PointedFlowScalarBounded (X.term i) C

theorem uniformScalarBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    UniformScalarBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, hC, hscal, _⟩ := h
  exact ⟨epsStar, hepsStar, C, hC, hscal⟩

theorem uniformRmNormSqBoundShell_of_uniformScalarBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : UniformScalarBoundShell.{u} kappa sigma Phi) :
    UniformRmNormSqBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, _, hscal⟩ := h
  exact ⟨epsStar, hepsStar, fun eps heps hle X =>
    uniformRmNormSqBound_of_uniformScalarBound_and_pinching hPhi X (hscal eps heps hle X)⟩

theorem uniformRmNormSqBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    UniformRmNormSqBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, _, hscal, hric⟩ := h
  exact ⟨epsStar, hepsStar, fun eps heps hle X =>
    uniformRmNormSqBound_of_uniformScalarBound_and_ricciNonnegative X
      (hscal eps heps hle X) (hric eps heps hle X)⟩

theorem uniformRmNormSqBoundShell_of_uniformScalarBound_and_curvatureOperatorNonnegative
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {epsStar C : ℝ} (hepsStar : 0 < epsStar)
    (hscal : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        ∀ i : ℕ, PointedFlowScalarBounded (X.term i) C)
    (hcone : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ t ∈ (X.interval i).carrier,
          PointedFlowNonnegativeCurvatureOperator (X.term i) t) :
    UniformRmNormSqBoundShell.{u} kappa sigma Phi :=
  ⟨epsStar, hepsStar, fun eps heps hle X =>
    uniformRmNormSqBound_of_uniformScalarBound_and_curvatureOperatorNonnegative X
      (hscal eps heps hle X) (hcone eps heps hle X)⟩

theorem boundedAtDistanceShell_of_uniformScalarBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : UniformScalarBoundShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_uniformRmNormSqBoundShell
    (uniformRmNormSqBoundShell_of_uniformScalarBoundShell hPhi h)

theorem boundedAtDistanceShell_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_uniformRmNormSqBoundShell
    (uniformRmNormSqBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell h)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
