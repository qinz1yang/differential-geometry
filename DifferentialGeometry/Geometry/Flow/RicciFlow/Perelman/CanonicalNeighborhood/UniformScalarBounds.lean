module

public import DifferentialGeometry.Analysis.Pinching.Rescale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalDerivativeBoundReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NoControlledRadiusShell
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLocalPropagationOfHarnackCollapse

@[expose] public section

section UniformScalarBound

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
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
  have hbridge : RmNormBoundOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S (2 * Real.sqrt 3) :=
    fun t' w' basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t' w'
        basis horth ha
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by positivity) hbridge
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
  have hsqrt : Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y) ≤
      2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1)) :=
    le_trans hrm hle
  have hnonneg : 0 ≤ Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y)
  have hsq : Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y ≤
      (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := by
    rw [← Real.sq_sqrt hnonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  calc (X.term i).rmNormSq t y
      = CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y :=
        rmNormSq_eq_curvDerivNormSq X i t y
    _ = Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y := rfl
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

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end UniformScalarBound

section UniformScalarUpperBound

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

abbrev UniformScalarUpperBoundShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∃ C : ℝ, 0 < C ∧
      ∀ i : ℕ, ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
        (X.term i).S.scalar t x ≤ C

abbrev UniformTerminalScalarUpperBoundShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∃ C : ℝ, 0 < C ∧
      ∀ i : ℕ, ∀ x : (X.term i).M, (X.term i).S.scalar 0 x ≤ C

theorem uniformScalarUpperBoundShell_of_uniformScalarBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundShell.{u} kappa sigma Phi) :
    UniformScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, hC, hscal⟩ := h
  exact ⟨epsStar, hepsStar, fun eps heps hle X =>
    ⟨C, hC, fun i t ht x => (hscal eps heps hle X i t ht x).2⟩⟩

theorem uniformScalarUpperBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    UniformScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, hC, hscal, _⟩ := h
  exact ⟨epsStar, hepsStar, fun eps heps hle X =>
    ⟨C, hC, fun i t ht x => (hscal eps heps hle X i t ht x).2⟩⟩

theorem uniformTerminalScalarUpperBoundShell_of_uniformScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarUpperBoundShell.{u} kappa sigma Phi) :
    UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hb⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X => ?_⟩
  obtain ⟨C, hC, hbd⟩ := hb eps heps hle X
  exact ⟨C, hC, fun i x => hbd i 0 (by rw [X.carrier_eq i]; exact
    ⟨by linarith [X.depth_pos i], le_rfl⟩) x⟩

theorem boundedAtDistance_of_terminalScalarUpperBound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {C : ℝ} (h : ∀ i : ℕ, ∀ x : (X.term i).M, (X.term i).S.scalar 0 x ≤ C) :
    BoundedAtDistance X :=
  fun _ _ => ⟨C, fun i y _ => h i y⟩

theorem boundedAtDistanceShell_of_uniformTerminalScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hb⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X => ?_⟩
  obtain ⟨C, _hC, hbd⟩ := hb eps heps hle X
  exact boundedAtDistance_of_terminalScalarUpperBound X hbd

theorem boundedAtDistanceShell_of_uniformScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarUpperBoundShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_uniformTerminalScalarUpperBoundShell
    (uniformTerminalScalarUpperBoundShell_of_uniformScalarUpperBoundShell h)

theorem exists_curvatureBoundedWithin_of_uniformTerminalScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi) :
    ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r := by
  obtain ⟨epsStar, hepsStar, hb⟩ := h
  refine ⟨epsStar, 1, hepsStar, one_pos, fun eps heps hle X => ?_⟩
  obtain ⟨C, _hC, hbd⟩ := hb eps heps hle X
  exact ⟨C, fun i y _ => hbd i y⟩

theorem pointedFlowRmNormSqBounded_of_scalarUpperBounded_and_pinching
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) {C : ℝ}
    (hscal : ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
      (X.term i).S.scalar t x ≤ C) (hQ : 1 ≤ X.scale i) :
    PointedFlowRmNormSqBounded (X.term i)
      ((2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2) := by
  intro t ht y
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hquarter : 4 * (max C 1 / 4) = max C 1 := by ring
  have hP : 0 < max C 1 / 4 := by positivity
  have hub : (X.term i).S.scalar t y ≤ 4 * (max C 1 / 4) := by
    rw [hquarter]
    exact le_trans (hscal t ht y) (le_max_left C 1)
  have hbridge : RmNormBoundOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S (2 * Real.sqrt 3) :=
    fun t' w' basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t' w'
        basis horth ha
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by positivity) hbridge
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
  have hsqrt : Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y) ≤
      2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1)) :=
    le_trans hrm hle
  have hnonneg : 0 ≤ Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y)
  have hsq : Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y ≤
      (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := by
    rw [← Real.sq_sqrt hnonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  calc (X.term i).rmNormSq t y
      = CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y :=
        rmNormSq_eq_curvDerivNormSq X i t y
    _ = Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t y := rfl
    _ ≤ (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := hsq

theorem uniformRmNormSqBound_of_uniformScalarUpperBound_and_pinching
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {C : ℝ}
    (hscal : ∀ i : ℕ, ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
      (X.term i).S.scalar t x ≤ C) :
    UniformRmNormSqBound X :=
  uniformRmNormSqBound_of_eventually X
    ((X.scale_tendsto.eventually (Filter.eventually_ge_atTop (1 : ℝ))).mono fun i hi =>
      pointedFlowRmNormSqBounded_of_scalarUpperBounded_and_pinching hPhi X i (hscal i) hi)

theorem uniformRmNormSqBoundShell_of_uniformScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : UniformScalarUpperBoundShell.{u} kappa sigma Phi) :
    UniformRmNormSqBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hb⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X => ?_⟩
  obtain ⟨C, _hC, hbd⟩ := hb eps heps hle X
  exact uniformRmNormSqBound_of_uniformScalarUpperBound_and_pinching hPhi X hbd

theorem uniformScalarUpperBoundShell_of_uniformRmNormSqBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformRmNormSqBoundShell.{u} kappa sigma Phi) :
    UniformScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hb⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X => ?_⟩
  obtain ⟨K, hK⟩ := hb eps heps hle X
  refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max K 0) + 1,
    by positivity, ?_⟩
  intro i t ht x
  have hrm : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) x 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) x) ≤ max K 0 :=
    le_trans (hK i t ht x) (le_max_left K 0)
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric t) x
  have hdimT : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) = Module.finrank ℝ ThreeSpace := rfl
  rw [hdimT] at hscal
  have hkey : (X.term i).S.scalar t x ≤
      (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max K 0) :=
    le_trans (le_abs_self _) (le_trans hscal
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))
  linarith

theorem uniformScalarUpperBoundShell_iff_uniformRmNormSqBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    UniformScalarUpperBoundShell.{u} kappa sigma Phi ↔
      UniformRmNormSqBoundShell.{u} kappa sigma Phi :=
  ⟨uniformRmNormSqBoundShell_of_uniformScalarUpperBoundShell hPhi,
    uniformScalarUpperBoundShell_of_uniformRmNormSqBoundShell⟩

theorem exists_scalarUpperBound_of_source_bound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
      (X.term i).S.scalar t x ≤ C := by
  obtain ⟨C', hC'⟩ := X.source_bound i
  refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0) + 1,
    by positivity, ?_⟩
  intro t ht x
  have hrm : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) x 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) x) ≤ max C' 0 :=
    le_trans (hC' t ht x) (le_max_left C' 0)
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric t) x
  have hdimT : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) = Module.finrank ℝ ThreeSpace := rfl
  rw [hdimT] at hscal
  have hkey : (X.term i).S.scalar t x ≤
      (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0) :=
    le_trans (le_abs_self _) (le_trans hscal
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))
  linarith

theorem exists_curvatureBoundedWithin_of_harnackCollapseBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : KappaSolutions.KLimHarnackCollapseBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa) :
    ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r := by
  obtain ⟨epsStar, r, hepsStar, hr, hbound⟩ :=
    exists_pos_curvatureBoundedWithin_of_modelScale (kappa := kappa)
      (modelCurvatureBoundNearBase_of_harnackCollapseBound (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by simp [ThreeSpace]) h)
  exact ⟨epsStar, r, hepsStar, hr, fun eps heps hle X =>
    hbound eps heps hle sigma hsigma Phi hPhi X⟩

theorem boundedAtDistanceShell_of_harnackCollapseBound_and_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : KappaSolutions.KLimHarnackCollapseBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hesc : NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_noSubsequenceCurvatureEscapeShell
    (exists_curvatureBoundedWithin_of_harnackCollapseBound hsigma hPhi h) hesc

theorem noSubsequenceCurvatureEscapeShell_iff_boundedAtDistanceShell_of_harnackCollapseBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : KappaSolutions.KLimHarnackCollapseBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi ↔
      BoundedAtDistanceShell.{u} kappa sigma Phi :=
  noSubsequenceCurvatureEscapeShell_iff_boundedAtDistanceShell_of_smallScale
    (exists_curvatureBoundedWithin_of_harnackCollapseBound hsigma hPhi h)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end UniformScalarUpperBound
