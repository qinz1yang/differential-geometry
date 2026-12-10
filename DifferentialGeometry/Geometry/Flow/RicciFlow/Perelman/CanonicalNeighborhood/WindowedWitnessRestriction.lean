module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

def WindowedModelWitness.monoOfRegular {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S D)
    {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hde : delta ≤ eps) (he : eps < 1)
    (hreg : ∀ s ∈ Set.Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular) :
    WindowedModelWitness eps kappa S D x t := by
  have heps : 0 < eps := W.eps_pos.trans_le hde
  have hdepth := modelDepth_anti W.eps_pos hde
  have htimes : Set.Icc (-modelDepth eps) 0 ⊆ Set.Icc (-modelDepth delta) 0 :=
    Set.Icc_subset_Icc (by linarith) le_rfl
  have hball : riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
      W.model.basepoint (modelRadius eps) ⊆
        riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
          W.model.basepoint (modelRadius delta) :=
    riemannianClosedBallOf_mono _ _ (modelRadius_anti W.eps_pos hde)
  refine
    { eps_pos := heps
      eps_lt_one := he
      time_mem := W.time_mem
      scalar_pos := W.scalar_pos
      window_mem := ?_
      model := W.model
      model_ancient := W.model_ancient
      model_scalar_base := W.model_scalar_base
      embedding := W.embedding
      buffered_ball := ?_
      base_map := W.base_map
      comparison :=
        { pullback := W.comparison.pullback
          pullback_eq := fun s y hy v => W.comparison.pullback_eq s y (hball hy) v
          jet := W.comparison.jet
          jet_zero := W.comparison.jet_zero
          jet_succ := ?_
          equivalence := ?_
          close := ?_ }
      source_capture := ?_ }
  · have hinv : (eps * S.scalar t x)⁻¹ ≤ (delta * S.scalar t x)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos W.eps_pos W.scalar_pos)
        (mul_le_mul_of_nonneg_right hde W.scalar_pos.le)
    intro s hs
    exact W.window_mem ⟨by linarith [hs.1], hs.2⟩
  · exact (riemannianClosedBallOf_mono _ _
      (show modelRadius eps + 1 ≤ modelRadius delta + 1 by
        linarith [modelRadius_anti W.eps_pos hde])).trans W.buffered_ball
  · intro k s hs y hy v
    rcases hde.eq_or_lt with heq | hlt
    · subst eps
      exact W.comparison.jet_succ k s hs y hy v
    have hleft : -modelDepth delta < -modelDepth eps := by
      have h := one_div_lt_one_div_of_lt W.eps_pos hlt
      simpa only [one_div, modelDepth, neg_lt_neg_iff] using h
    have hright : -modelDepth eps < 0 := neg_lt_zero.mpr (inv_pos.mpr heps)
    apply DifferentialGeometry.Analysis.timeJets_restrict (fun n a => W.comparison.jet n a y v) hleft hright ?_
      (fun n a ha => W.comparison.jet_succ n a ha y (hball hy) v) k s hs
    have htime : ContDiff ℝ ∞ (parabolicTime t (S.scalar t x)) :=
      contDiff_const.add (contDiff_id.div_const _)
    have hsource := (hS.smoothMetric.coeff (W.embedding y)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0))
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1))).comp htime.contDiffOn hreg
    have hscaled : ContDiffOn ℝ ∞
        (fun a => (rescaledMetric S t (S.scalar t x) W.scalar_pos a).inner
          (W.embedding y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1))) (Set.Ioo (-modelDepth delta) 0) := by
      simpa only [rescaledMetric, scaleMetric_inner, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
        Function.comp_def, smul_eq_mul] using
        hsource.const_smul (S.scalar t x)
    have hpull : ContDiffOn ℝ ∞ (fun a => W.comparison.pullback a y v)
        (Set.Ioo (-modelDepth delta) 0) :=
      hscaled.congr (fun a _ => W.comparison.pullback_eq a y (hball hy) v)
    have hmodel : ContDiffOn ℝ ∞
        (fun a => (W.model.S.metric a).inner y (v 0) (v 1))
        (Set.Ioo (-modelDepth delta) 0) :=
      (W.model.isSolution.smoothMetric.coeff y (v 0) (v 1)).mono (fun _ ha => ha.2)
    exact (hpull.sub hmodel).congr (fun a _ => W.comparison.jet_zero a y v)
  · intro s hs y hy v
    obtain ⟨hl, hu⟩ := W.comparison.equivalence s (htimes hs) y (hball hy) v
    have hn := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric s) y v
    constructor <;> nlinarith
  · intro a b hab s hs y hy
    exact (W.comparison.close a b (hab.trans (modelOrder_anti W.eps_pos hde))
      s (htimes hs) y (hball hy)).trans hde
  · exact (DifferentialGeometry.riemannianBallOf_mono _ _
      (sub_le_sub_right (modelRadius_anti W.eps_pos hde) 1)).trans W.source_capture

theorem orientedWitness_mono_of_regular {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    (hS : IsSolutionOn S D) (o : TangentOrientationSection M)
    {delta eps kappa : ℝ} (hde : delta ≤ eps) (he : eps < 1) {x : M} {t : ℝ}
    (hreg : ∀ s ∈ Set.Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    (hw : OrientedWitness S D o delta kappa x t) :
    OrientedWitness S D o eps kappa x t := by
  obtain ⟨W, oN, hO⟩ := hw
  exact ⟨W.monoOfRegular hS hde he hreg, oN, hO⟩

theorem orientedWitness_mono_closed {T : ℝ} {hT : 0 ≤ T}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT)) (o : TangentOrientationSection M)
    {delta eps kappa : ℝ} (hde : delta ≤ eps) (he : eps < 1)
    {x : M} {t : ℝ} (hw : OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT) o delta kappa x t) :
    OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT) o eps kappa x t := by
  obtain ⟨W, oN, hO⟩ := hw
  have hstart : 0 ≤ t - (delta * S.scalar t x)⁻¹ := by
    exact (W.window_mem ⟨le_rfl, sub_le_self _
      (inv_nonneg.mpr (mul_nonneg W.eps_pos.le W.scalar_pos.le))⟩).1
  have hstart' : 0 ≤ t + (-modelDepth delta) / S.scalar t x := by
    simpa only [modelDepth, mul_inv, div_eq_mul_inv, neg_mul, sub_eq_add_neg] using hstart
  have hreg : ∀ s ∈ Set.Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈
        (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT).regular := by
    intro s hs
    have hl := div_lt_div_of_pos_right hs.1 W.scalar_pos
    have hr := div_neg_of_neg_of_pos hs.2 W.scalar_pos
    have ht := W.time_mem.2
    exact ⟨by change 0 < t + s / S.scalar t x; linarith,
      by change t + s / S.scalar t x < T; linarith⟩
  exact ⟨W.monoOfRegular hS hde he hreg, oN, hO⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
