module

public import DifferentialGeometry.Geometry.Neck.SpatialTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckTransport
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTowerNonempty
public import DifferentialGeometry.Geometry.Metric.Convergence.PartialPullbackComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessTimeRegularity
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem WindowedModelWitness.exists_strongNeck_of_model
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    (hS : IsSolutionOn S D) {delta kappa alpha : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    (nk : StrongNeck W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (Geometry.Neck.neckModelTolerance alpha) W.model.basepoint 0)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (hdelta : delta ≤ Geometry.Neck.neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ modelOrder delta)
    (houter : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹,
      nk.map y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
        W.model.basepoint (modelRadius delta)) :
    ∃ nk' : StrongNeck S D (2 * alpha) x t,
      nk'.map = Geometry.Metric.partialDiffeomorphTransMixed nk.map W.embedding := by
  have hdepth : 1 < modelDepth delta := (one_lt_inv₀ W.eps_pos).mpr W.eps_lt_one
  have htimes : Icc (-1 : ℝ) 0 ⊆ Icc (-modelDepth delta) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hmodel (s : ℝ) :
      rescaledMetric W.model.S 0 (W.model.S.scalar 0 W.model.basepoint) nk.Q_pos s =
        W.model.S.metric s := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    have hscalar : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
    simp only [rescaledMetric, scaleMetric_inner, hscalar, parabolicTime, div_one, zero_add,
      one_mul]
  let cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn
      (rescaledMetric W.model.S 0 (W.model.S.scalar 0 W.model.basepoint) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) W.scalar_pos) W.embedding
      (riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
        W.model.basepoint (modelRadius delta)) (Icc (-1 : ℝ) 0) (modelOrder delta) delta :=
    { pullback := W.comparison.pullback
      pullback_eq := W.comparison.pullback_eq
      jet := W.comparison.jet
      jet_zero := by
        intro s y v
        rw [hmodel s]
        exact W.comparison.jet_zero s y v
      jet_succ := by
        intro b s hs y hy v
        exact ((W.hasDerivWithinAt_comparison_jet_unit hS hreg b hs y hy v).derivWithin
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs)).symm
      equivalence := by
        intro s hs y hy v
        rw [hmodel s]
        exact W.comparison.equivalence s (htimes hs) y hy v
      close := by
        intro a b hab s hs y hy
        rw [hmodel s]
        exact W.comparison.close a b hab s (htimes hs) y hy }
  have hVsource : riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
      W.model.basepoint (modelRadius delta) ⊆ W.embedding.source :=
    (riemannianClosedBallOf_mono _ _ (by linarith : modelRadius delta ≤ modelRadius delta + 1)).trans
      W.buffered_ball
  have htime : Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier := by
    have hinv : (S.scalar t x)⁻¹ ≤ (delta * S.scalar t x)⁻¹ :=
      inv_anti₀ (mul_pos W.eps_pos W.scalar_pos)
        (mul_le_of_le_one_left W.scalar_pos.le W.eps_lt_one.le)
    intro s hs
    exact W.window_mem ⟨by linarith [hs.1], hs.2⟩
  apply nk.exists_transport_of_local_comparisons W.scalar_pos W.embedding cmp ha hsmall
    W.eps_pos.le hdelta horder W.base_map houter hVsource htime
  · intro b s hs z hz v
    obtain ⟨y, hy, rfl⟩ := hz
    exact (W.hasDerivWithinAt_comparison_jet_unit hS hreg b hs (nk.map y)
      (houter y hy) v).differentiableWithinAt
  · intro b s hs _hu y hy v
    have hsub := Geometry.Neck.neck_window_subset_of_le (Geometry.Neck.neckModelTolerance_pos ha) (Geometry.Neck.neckModelTolerance_le alpha)
    exact (nk.hasDerivWithinAt_comparison_jet_of_ancient W.model.isSolution b hs y
      (hsub hy) v).differentiableWithinAt

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
