module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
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
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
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
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Geometry.Metric.Comparison.JetRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem WindowedModelWitness.comparison_jet_zero_contDiffWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    (hS : IsSolutionOn S D) {delta kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    {s : ℝ} (hs : s ∈ Ioc (-modelDepth delta) 0) (y : W.model.M)
    (hy : y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
      W.model.basepoint (modelRadius delta)) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    ContDiffWithinAt ℝ ∞ (fun r => W.comparison.jet 0 r y v)
      (Icc (-modelDepth delta) 0) s := by
  let a : ℝ := -modelDepth delta
  let c : ℝ := (a + s) / 2
  let Q : ℝ := S.scalar t x
  have hQ : 0 < Q := W.scalar_pos
  have hac : a < c := by dsimp [a, c]; linarith only [hs.1]
  have hcs : c < s := by dsimp [a, c]; linarith only [hs.1]
  have hc : c < 0 := lt_of_lt_of_le hcs hs.2
  have htac : parabolicTime t Q a < parabolicTime t Q c := by
    dsimp only [parabolicTime]
    simpa only [add_comm] using add_lt_add_left (div_lt_div_of_pos_right hac hQ) t
  have hct : parabolicTime t Q c < t := by
    dsimp only [parabolicTime]
    calc
      t + c / Q < t + 0 := by
        simpa only [add_comm] using add_lt_add_left (div_neg_of_neg_of_pos hc hQ) t
      _ = t := add_zero t
  have hstart : parabolicTime t Q a = t - (delta * S.scalar t x)⁻¹ := by
    simp only [parabolicTime, a, Q, modelDepth, mul_inv, div_eq_mul_inv, neg_mul,
      sub_eq_add_neg]
  have hslab : Icc (parabolicTime t Q a) t ⊆ D.carrier := by
    rw [hstart]
    exact W.window_mem
  have hreg' : Ioo (parabolicTime t Q a) t ⊆ D.regular := by
    intro r hr
    have hleft : a < (r - t) * Q := by
      apply (div_lt_iff₀ hQ).mp
      have hr1 : t + a / Q < r := hr.1
      linarith only [hr1]
    have hright : (r - t) * Q < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hr.2) hQ
    have hh := hreg ((r - t) * Q) ⟨hleft, hright⟩
    have heq : parabolicTime t (S.scalar t x) ((r - t) * Q) = r := by
      change t + ((r - t) * Q) / Q = r
      rw [mul_div_cancel_right₀ _ hQ.ne']
      ring
    rwa [heq] at hh
  let w : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W.embedding y) :=
    fun j => mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v j)
  have hsource0 := (tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := W.embedding y) w).contDiff.comp_contDiffOn
    (metricTensor_contDiffOn_time S hS htac hct hslab hreg' (W.embedding y))
  have htime : ContDiff ℝ ∞ (parabolicTime t Q) :=
    contDiff_const.add (contDiff_id.div_const Q)
  have hmap : MapsTo (parabolicTime t Q) (Icc c 0) (Icc (parabolicTime t Q c) t) := by
    intro r hr
    constructor
    · dsimp only [parabolicTime]
      simpa only [add_comm] using add_le_add_left (div_le_div_of_nonneg_right hr.1 hQ.le) t
    · change t + r / Q ≤ t
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hr.2 hQ.le)
  have hsource : ContDiffOn ℝ ∞
      (fun r => (S.metric (parabolicTime t Q r)).inner (W.embedding y) (w 0) (w 1))
      (Icc c 0) := by
    have hh := hsource0.comp htime.contDiffOn hmap
    change ContDiffOn ℝ ∞
      (fun r => metricTensorField (S.metric (parabolicTime t Q r)) (W.embedding y) w)
      (Icc c 0) at hh
    simpa only [metricTensorField_apply] using hh
  have hscaled : ContDiffOn ℝ ∞
      (fun r => (rescaledMetric S t (S.scalar t x) W.scalar_pos r).inner
        (W.embedding y) (w 0) (w 1)) (Icc c 0) := by
    simpa only [rescaledMetric, scaleMetric_inner, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
      Function.comp_def, smul_eq_mul, Q] using hsource.const_smul Q
  have hpull : ContDiffOn ℝ ∞ (fun r => W.comparison.pullback r y v) (Icc c 0) :=
    hscaled.congr (fun r _ => W.comparison.pullback_eq r y hy v)
  have hmodel0 := (tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := y) v).contDiff.comp_contDiffOn
    (metricTensor_contDiffOn_time W.model.S W.model.isSolution hac hc
      (fun _ hr => hr.2) (fun _ hr => hr.2) y)
  have hmodel : ContDiffOn ℝ ∞
      (fun r => (W.model.S.metric r).inner y (v 0) (v 1)) (Icc c 0) := by
    change ContDiffOn ℝ ∞
      (fun r => metricTensorField (W.model.S.metric r) y v) (Icc c 0) at hmodel0
    simpa only [metricTensorField_apply] using hmodel0
  have hzero : ContDiffOn ℝ ∞ (fun r => W.comparison.jet 0 r y v) (Icc c 0) :=
    (hpull.sub hmodel).congr (fun r _ => W.comparison.jet_zero r y v)
  apply (hzero s ⟨hcs.le, hs.2⟩).congr_set
  filter_upwards [Ioi_mem_nhds hcs] with r hr
  change (c ≤ r ∧ r ≤ 0) ↔ (-modelDepth delta ≤ r ∧ r ≤ 0)
  have hcr : c < r := hr
  have har : -modelDepth delta < r := hac.trans hcr
  simp only [hcr.le, har.le, true_and]

theorem WindowedModelWitness.comparison_jet_contDiffWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    (hS : IsSolutionOn S D) {delta kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    (q : ℕ) {s : ℝ} (hs : s ∈ Ioc (-modelDepth delta) 0) (y : W.model.M)
    (hy : y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
      W.model.basepoint (modelRadius delta)) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    ContDiffWithinAt ℝ ∞ (fun r => W.comparison.jet q r y v)
      (Icc (-modelDepth delta) 0) s := by
  have hset (r : ℝ) (hr : r ∈ Ioc (-modelDepth delta) 0) :
      Ioc (-modelDepth delta) 0 =ᶠ[𝓝 r] Icc (-modelDepth delta) 0 := by
    filter_upwards [Ioi_mem_nhds hr.1] with x hx
    exact ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  have hzero : ContDiffOn ℝ ∞ (fun r => W.comparison.jet 0 r y v)
      (Ioc (-modelDepth delta) 0) := by
    intro r hr
    exact (W.comparison_jet_zero_contDiffWithinAt hS hreg hr y hy v).congr_set
      (hset r hr).symm
  refine ((DifferentialGeometry.Geometry.Metric.Comparison.contDiffOn_of_derivWithin_tower
    (uniqueDiffOn_Ioc _ _) (fun b r => W.comparison.jet b r y v) hzero ?_ q) s hs).congr_set
      (hset s hs)
  intro b r hr
  rw [W.comparison.jet_succ b r ⟨hr.1.le, hr.2⟩ y hy v]
  exact derivWithin_congr_set (hset r hr).symm

theorem WindowedModelWitness.hasDerivWithinAt_comparison_jet
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    (hS : IsSolutionOn S D) {delta kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    (q : ℕ) {s : ℝ} (hs : s ∈ Ioc (-modelDepth delta) 0) (y : W.model.M)
    (hy : y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
      W.model.basepoint (modelRadius delta)) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    HasDerivWithinAt (fun r => W.comparison.jet q r y v)
      (W.comparison.jet (q + 1) s y v) (Icc (-modelDepth delta) 0) s := by
  rw [W.comparison.jet_succ q s ⟨hs.1.le, hs.2⟩ y hy v]
  exact ((W.comparison_jet_contDiffWithinAt hS hreg q hs y hy v).differentiableWithinAt
    (by simp)).hasDerivWithinAt

theorem WindowedModelWitness.hasDerivWithinAt_comparison_jet_unit
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    (hS : IsSolutionOn S D) {delta kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    (q : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) (y : W.model.M)
    (hy : y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
      W.model.basepoint (modelRadius delta)) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    HasDerivWithinAt (fun r => W.comparison.jet q r y v)
      (W.comparison.jet (q + 1) s y v) (Icc (-1 : ℝ) 0) s := by
  have hdepth : 1 < modelDepth delta := (one_lt_inv₀ W.eps_pos).mpr W.eps_lt_one
  have hs' : s ∈ Ioc (-modelDepth delta) 0 := ⟨by linarith [hs.1], hs.2⟩
  apply (W.hasDerivWithinAt_comparison_jet hS hreg q hs' y hy v).mono
  intro r hr
  exact ⟨by linarith [hr.1], hr.2⟩

private theorem StrongNeck.comparison_jet_zero_contDiffOn
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S D)
    {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S D eps x t)
    {a c : ℝ} (hac : a < c) (hc : c < 0)
    (hslab : Icc (parabolicTime t (S.scalar t x) a) t ⊆ D.carrier)
    (hreg : Ioo (parabolicTime t (S.scalar t x) a) t ⊆ D.regular)
    (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y) :
    ContDiffOn ℝ ∞ (fun s => nk.comparison.jet 0 s y v) (Icc c 0) := by
  let Q : ℝ := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  have htac : parabolicTime t Q a < parabolicTime t Q c := by
    dsimp only [parabolicTime]
    linarith [div_lt_div_of_pos_right hac hQ]
  have hct : parabolicTime t Q c < t := by
    dsimp only [parabolicTime]
    have hh := div_neg_of_neg_of_pos hc hQ
    linarith
  let w : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map y) := fun j => mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map y (v j)
  have hsource0 := (tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := nk.map y) w).contDiff.comp_contDiffOn
    (metricTensor_contDiffOn_time S hS htac hct hslab hreg (nk.map y))
  have htime : ContDiff ℝ ∞ (parabolicTime t Q) :=
    contDiff_const.add (contDiff_id.div_const Q)
  have hmap : MapsTo (parabolicTime t Q) (Icc c 0)
      (Icc (parabolicTime t Q c) t) := by
    intro r hr
    constructor
    · dsimp only [parabolicTime]
      linarith [div_le_div_of_nonneg_right hr.1 hQ.le]
    · change t + r / Q ≤ t
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hr.2 hQ.le)
  have hsource : ContDiffOn ℝ ∞
      (fun r => (S.metric (parabolicTime t Q r)).inner (nk.map y) (w 0) (w 1))
      (Icc c 0) := by
    have hh := hsource0.comp htime.contDiffOn hmap
    change ContDiffOn ℝ ∞
      (fun r => metricTensorField (S.metric (parabolicTime t Q r)) (nk.map y) w)
      (Icc c 0) at hh
    simpa only [metricTensorField_apply] using hh
  have hscaled : ContDiffOn ℝ ∞
      (fun r => (rescaledMetric S t (S.scalar t x) nk.Q_pos r).inner
        (nk.map y) (w 0) (w 1)) (Icc c 0) := by
    simpa only [rescaledMetric, scaleMetric_inner, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
      Function.comp_def, smul_eq_mul, Q] using hsource.const_smul Q
  have hpull : ContDiffOn ℝ ∞ (fun r => nk.comparison.pullback r y v) (Icc c 0) :=
    hscaled.congr (fun r _ => nk.comparison.pullback_eq r y hy v)
  have hcylinder : ContDiffOn ℝ ∞
      (fun r => (nk.cylinder.metric r).inner y (v 0) (v 1)) (Icc c 0) := by
    have hh : ContDiff ℝ ∞ (fun r : ℝ =>
        2 * (1 - r) * inner ℝ
          (show ThreeSpace from mfderiv DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 (v 0).1)
          (show ThreeSpace from mfderiv DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 (v 1).1) +
            (v 0).2 * (v 1).2) := by fun_prop
    exact hh.contDiffOn.congr (fun r hr => nk.cylinder.inner_eq r hr.2 y (v 0) (v 1))
  exact (hpull.sub hcylinder).congr (fun r _ => nk.comparison.jet_zero r y v)

private theorem StrongNeck.comparison_jet_zero_contDiffWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S D)
    {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S D eps x t)
    (hreg : ∀ s ∈ Ioo (-1 : ℝ) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y) :
    ContDiffWithinAt ℝ ∞ (fun r => nk.comparison.jet 0 r y v) (Icc (-1 : ℝ) 0) s := by
  let Q : ℝ := S.scalar t x
  let c : ℝ := (-1 + s) / 2
  have hQ : 0 < Q := nk.Q_pos
  have hac : -1 < c := by dsimp [c]; linarith [hs.1]
  have hcs : c < s := by dsimp [c]; linarith [hs.1]
  have hc : c < 0 := lt_of_lt_of_le hcs hs.2
  have hstart : parabolicTime t (S.scalar t x) (-1) = t - (S.scalar t x)⁻¹ := by
    simp only [parabolicTime, neg_div, one_div, sub_eq_add_neg]
  have hslab : Icc (parabolicTime t (S.scalar t x) (-1)) t ⊆ D.carrier := by
    rw [hstart]
    exact nk.time_domain
  have hreg' : Ioo (parabolicTime t (S.scalar t x) (-1)) t ⊆ D.regular := by
    intro r hr
    have hleft : -1 < (r - t) * Q := by
      apply (div_lt_iff₀ hQ).mp
      have hr1 : t + (-1) / Q < r := hr.1
      linarith
    have hright : (r - t) * Q < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hr.2) hQ
    have hh := hreg ((r - t) * Q) ⟨hleft, hright⟩
    have heq : parabolicTime t (S.scalar t x) ((r - t) * Q) = r := by
      change t + ((r - t) * Q) / Q = r
      rw [mul_div_cancel_right₀ _ hQ.ne']
      ring
    rwa [heq] at hh
  have hzero := nk.comparison_jet_zero_contDiffOn hS hac hc hslab hreg' y hy v
  apply (hzero s ⟨hcs.le, hs.2⟩).congr_set
  filter_upwards [Ioi_mem_nhds hcs] with r hr
  change (c ≤ r ∧ r ≤ 0) ↔ (-1 ≤ r ∧ r ≤ 0)
  have hcr : c < r := hr
  have har : -1 < r := hac.trans hcr
  simp only [hcr.le, har.le, true_and]

theorem StrongNeck.comparison_jet_contDiffWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S D)
    {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S D eps x t)
    (hreg : ∀ s ∈ Ioo (-1 : ℝ) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    (q : ℕ) {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y) :
    ContDiffWithinAt ℝ ∞ (fun r => nk.comparison.jet q r y v) (Icc (-1 : ℝ) 0) s := by
  have hset (r : ℝ) (hr : r ∈ Ioc (-1 : ℝ) 0) :
      Ioc (-1 : ℝ) 0 =ᶠ[𝓝 r] Icc (-1 : ℝ) 0 := by
    filter_upwards [Ioi_mem_nhds hr.1] with x hx
    exact ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  have hzero : ContDiffOn ℝ ∞ (fun r => nk.comparison.jet 0 r y v)
      (Ioc (-1 : ℝ) 0) := by
    intro r hr
    exact (nk.comparison_jet_zero_contDiffWithinAt hS hreg hr y hy v).congr_set
      (hset r hr).symm
  refine ((DifferentialGeometry.Geometry.Metric.Comparison.contDiffOn_of_derivWithin_tower
    (uniqueDiffOn_Ioc _ _) (fun b r => nk.comparison.jet b r y v) hzero ?_ q) s hs).congr_set
      (hset s hs)
  intro b r hr
  rw [nk.comparison.jet_succ b r ⟨hr.1.le, hr.2⟩ y hy v]
  exact derivWithin_congr_set (hset r hr).symm

theorem StrongNeck.hasDerivWithinAt_comparison_jet
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S D)
    {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S D eps x t)
    (hreg : ∀ s ∈ Ioo (-1 : ℝ) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    (q : ℕ) {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y) :
    HasDerivWithinAt (fun r => nk.comparison.jet q r y v)
      (nk.comparison.jet (q + 1) s y v) (Icc (-1 : ℝ) 0) s := by
  rw [nk.comparison.jet_succ q s ⟨hs.1.le, hs.2⟩ y hy v]
  exact ((nk.comparison_jet_contDiffWithinAt hS hreg q hs y hy v).differentiableWithinAt
    (by simp)).hasDerivWithinAt

theorem StrongNeck.comparison_jet_contDiffOn_of_ancient
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps x t)
    (q : ℕ) (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y) :
    ContDiffOn ℝ ∞ (fun s => nk.comparison.jet q s y v) (Icc (-1 : ℝ) 0) := by
  have ht : t ≤ 0 := nk.time_domain
    ⟨sub_le_self _ (inv_nonneg.mpr nk.Q_pos.le), le_rfl⟩
  have hzero := nk.comparison_jet_zero_contDiffOn hS
    (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0)
    (fun _ hr => hr.2.trans ht) (fun _ hr => hr.2.trans_le ht) y hy v
  exact DifferentialGeometry.Geometry.Metric.Comparison.contDiffOn_of_derivWithin_tower
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0))
    (fun b r => nk.comparison.jet b r y v) hzero
    (fun b r hr => nk.comparison.jet_succ b r hr y hy v) q

theorem StrongNeck.hasDerivWithinAt_comparison_jet_of_ancient
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps x t)
    (q : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0)
    (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y) :
    HasDerivWithinAt (fun r => nk.comparison.jet q r y v)
      (nk.comparison.jet (q + 1) s y v) (Icc (-1 : ℝ) 0) s := by
  rw [nk.comparison.jet_succ q s hs y hy v]
  exact ((nk.comparison_jet_contDiffOn_of_ancient hS q y hy v s hs).differentiableWithinAt
    (by simp)).hasDerivWithinAt

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
