module

public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicRmBallAtBase
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBalls
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section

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

theorem rmNormSq_eq_curvDerivNormSq {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) (t : ℝ) (y : (X.term i).M) :
    (X.term i).rmNormSq t y =
      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y := by
  rw [PointedFlowData.rmNormSq, CurvatureOperator.Derivatives.curvDerivNormSq]
  congr 1

private theorem exists_scalar_le_of_source_bound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, i < N → ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      (X.term i).S.scalar t y ≤ C := by
  induction N with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨C', hC'⟩ := X.source_bound N
    have hpos : 0 < (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
        Real.sqrt (max C' 0) + 1 := by
      have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
      have hnn : 0 ≤ Real.sqrt (max C' 0) := Real.sqrt_nonneg _
      nlinarith
    refine ⟨max C ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0) + 1),
      lt_max_of_lt_left hC, fun i hi t ht y => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (hb i hlt t ht y) (le_max_left _ _)
    · subst heq
      have hrm : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y 4
          (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y) ≤ max C' 0 :=
        le_trans (hC' t (hcarrier i ht) y) (le_max_left _ _)
      have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y
      have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) = Module.finrank ℝ ThreeSpace := rfl
      rw [hdim] at hscal
      have hkey : (X.term i).S.scalar t y ≤
          (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0) :=
        le_trans (le_abs_self _) (le_trans hscal
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))
      exact le_trans (le_trans hkey (le_add_of_nonneg_right zero_le_one)) (le_max_right _ _)

theorem terminalParabolicScalarBallBoundAtSameTime_of_eventually
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {start ρ : ℝ} (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) (X.term i).basepoint y ≤
        ENNReal.ofReal ρ →
      (X.term i).S.scalar t y ≤ C) :
    TerminalParabolicScalarBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hev⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Cexc, hCexc, hexc⟩ := exists_scalar_le_of_source_bound X start hcarrier N
  exact ⟨max C Cexc, lt_max_of_lt_left hC, fun i t ht y hy => by
    by_cases hi : i < N
    · exact le_trans (hexc i hi t ht y) (le_max_right _ _)
    · exact le_trans (hN i (le_of_not_gt hi) t ht y hy) (le_max_left _ _)⟩

theorem exists_terminalParabolicScalarBallBoundAtSameTime_baseScale
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar r C : ℝ, 0 < epsStar ∧ 0 < r ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            TerminalParabolicScalarBallBoundAtSameTime X 0 ρ := by
  obtain ⟨epsStar, r, C, hepsStar, hr, hC, hprop⟩ :=
    exists_eventually_scalar_le_at_boundedDistance (kappa := kappa) hmod
  refine ⟨epsStar, r, C, hepsStar, hr, hC, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X ρ hρ hρr
  refine terminalParabolicScalarBallBoundAtSameTime_of_eventually X ?_ ⟨C, hC, ?_⟩
  · intro i y hy
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i, hy.1], hy.2⟩
  · filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X] with i hi
    intro t ht y hy
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    refine hi y ?_
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    have hle' : (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
        (X.term i).basepoint y).toReal ≤ ρ := by
      simpa only [ENNReal.toReal_ofReal hρ.le] using hmono
    simpa only [DifferentialGeometry.Geometry.Neck.metricDistance] using le_trans hle' hρr

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
