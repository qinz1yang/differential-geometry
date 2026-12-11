module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormalizedTimeJets
public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Analysis.Calculus.AffineTimeReparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalNeckTimeWindow
public import DifferentialGeometry.Geometry.Neck.NeckTensorPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Parameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalNeckGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderTimeJetStability
public import DifferentialGeometry.Geometry.Neck.ScaleComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardNeckMetric.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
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
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Bundle Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
private local instance neckSigmaCompact (δ : ℝ) : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel
      (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)

private theorem cylinderReference_inner_eq_background
    (C : Geometry.Neck.CylinderReference) (δ v : ℝ) (hv : v ≤ 0) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (w : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (show DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ from z)) :
    (C.metric v).inner z.1 (w 0) (w 1) =
      (strongNeckBackgroundMetric δ v).inner z (w 0) (w 1) := by
  have hC := C.inner_eq v hv z.1 (w 0) (w 1)
  have hS := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner v (hv.trans_lt zero_lt_one)
    z.1.1 z.1.2 (w 0).1 (w 1).1 (w 0).2 (w 1).2
  have hrestrict := SmoothRiemannianMetric.restrictOpen_inner
    (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric v (hv.trans_lt zero_lt_one)) (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ)
      (show DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ from z) (w 0) (w 1)
  have hbg := strongNeckBackgroundMetric_of_nonpos δ v hv
  rw [hbg]
  convert (hC.trans hS.symm).trans hrestrict.symm using 1

private theorem normalizedNeck_map_mfderiv_eq
    (L : G.TerminalLimitMetric) {t eps δ : ℝ} {k : ℕ}
    {x : G.terminalRegularOpen} (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 t)
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hmap : ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (N.chart z).1 = nk.map z.1)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z) :
    mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart z v =
      mfderiv Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel nk.map z.1 v := by
  have hsource : z.1 ∈ nk.map.source := nk.domain
    ⟨mem_univ _, by have := z.2.1; linarith, z.2.2.trans_le hfit⟩
  have heq : (fun y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ => (N.chart y).1) =
      fun y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ => nk.map y.1 := funext hmap
  have hd := congrArg (fun f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → P.Carrier =>
    mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f z v) heq
  rw [DifferentialGeometry.mfderiv_subtypeVal_comp] at hd
  have hcomp := mfderiv_comp_apply z (nk.map.mdifferentiableAt (by simp) hsource)
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := Geometry.Neck.CylinderModel) (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) z).mdifferentiableAt v
  rw [DifferentialGeometry.mfderiv_subtype_val_apply] at hcomp
  exact hd.trans hcomp

theorem TerminalLimitMetric.strongNeck_comparison_timeJet_eq
    (L : G.TerminalLimitMetric)
    (B : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2)
    (hzero : ∀ t, B 0 t = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.extendedMetric t))
    (hderiv : ∀ q t, t ∈ Icc a s → ∀ y,
      HasDerivWithinAt (fun u => B q u y) (B (q + 1) t y) (Icc a s) t)
    {t eps δ : ℝ} {k : ℕ} {x : G.terminalRegularOpen}
    (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 t) (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hmap : ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (N.chart z).1 = nk.map z.1)
    (q : ℕ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (w : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (show DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ from z)) :
    nk.comparison.jet q v z.1 w =
      (G.flow.scalar t x.1 * (G.flow.scalar t x.1)⁻¹ ^ q) *
        B q (RicciFlow.parabolicTime t (G.flow.scalar t x.1) v) (N.chart z)
          (fun j => mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart z (w j)) -
        shrinkingCylinderTimeJet δ q v (show DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ from z) w := by
  let Q := G.flow.scalar t x.1
  have hdomain : z.1 ∈ (univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨mem_univ _, by have := z.2.1; linarith, z.2.2.trans_le hfit⟩
  have htime : ∀ u ∈ Icc (-1 : ℝ) 0, RicciFlow.parabolicTime t Q u ∈ Ico a s := by
    intro u hu
    apply nk.time_domain
    change t - Q⁻¹ ≤ t + u / Q ∧ t + u / Q ≤ t
    have hlo := div_le_div_of_nonneg_right hu.1 nk.Q_pos.le
    have hhi := div_nonpos_of_nonpos_of_nonneg hu.2 nk.Q_pos.le
    simp only [neg_div, one_div] at hlo
    constructor <;> linarith
  let slots := fun j => mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel N.chart z (w j)
  let F := fun q u => (Q * Q⁻¹ ^ q) * B q (RicciFlow.parabolicTime t Q u) (N.chart z) slots -
    shrinkingCylinderTimeJet δ q u (show DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ from z) w
  apply DifferentialGeometry.Analysis.derivWithin_tower_eq_of_hasDerivWithinAt (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0))
    (fun q u => nk.comparison.jet q u z.1 w) F
    (fun q u hu => nk.comparison.jet_succ q u hu z.1 hdomain w) ?_ ?_ q v hv
  · intro b u hu
    have hB := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_rescaled_time_tower_parabolicTime
      (fun q u => B q u (N.chart z) slots) t Q
      (fun u hu => (htime u hu).imp_right le_of_lt)
      (fun q u hu => (tensor0SEvalCLM (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) slots).hasFDerivAt.comp_hasDerivWithinAt
        u (hderiv q u hu (N.chart z))) b u hu
    have hC := shrinkingCylinderTimeJet_hasDerivWithinAt δ b hu z w
    exact hB.sub hC
  · intro u hu
    have h0 := nk.comparison.jet_zero u z.1 (fun i => (show TangentSpace Geometry.Neck.CylinderModel z.1 from w i))
    have hp := nk.comparison.pullback_eq u z.1 hdomain
      (fun i => (show TangentSpace Geometry.Neck.CylinderModel z.1 from w i))
    rw [h0, hp]
    dsimp [F]
    conv_rhs =>
      rw [pow_zero, mul_one, hzero, L.extendedMetric_before (htime u hu).2,
        DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply, SmoothRiemannianMetric.restrictOpen_inner]
    rw [cylinderReference_inner_eq_background nk.cylinder δ u hu.2 z w]
    change _ - _ = _ - (strongNeckBackgroundMetric δ u).inner z (w 0) (w 1)
    rw [sub_left_inj]
    have hder0 := normalizedNeck_map_mfderiv_eq L nk N hfit hmap z
      (show TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z from w 0)
    have hder1 := normalizedNeck_map_mfderiv_eq L nk N hfit hmap z
      (show TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z from w 1)
    rw [← hder0, ← hder1, ← hmap z]
    dsimp [slots]
    rfl

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

abbrev cylinderReferenceJet (δ : ℝ) (b : ℕ) (v : ℝ) :
    Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2 :=
  shrinkingCylinderTimeJet δ b v

theorem historical_neck_error_decomposition_bound
    {δ : ℝ} (A T : Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    {q Q : ℝ} (hq : 0 < q) (hQ : 0 < Q) {u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 0) (hv : v ∈ Icc (-1 : ℝ) 0)
    (b r : ℕ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
    tensor02CovDerivNormWith r
      ((Q * Q⁻¹ ^ b) • T - cylinderReferenceJet δ b v)
      (strongNeckBackgroundMetric δ v) (strongNeckBackgroundMetric δ v) x ≤
      |(Q / q) * (Q / q)⁻¹ ^ b| * Real.sqrt ((3 : ℝ) ^ (r + 2)) *
        tensor02CovDerivNormWith r
          ((q * q⁻¹ ^ b) • A - cylinderReferenceJet δ b u)
          (strongNeckBackgroundMetric δ u) (strongNeckBackgroundMetric δ u) x +
      |Q * Q⁻¹ ^ b| * Real.sqrt ((3 : ℝ) ^ (r + 2)) *
        tensor02CovDerivNormWith r (T - A)
          (strongNeckBackgroundMetric δ 0) (strongNeckBackgroundMetric δ 0) x +
      (|Q / q - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) := by
  exact DifferentialGeometry.RicciFlow.Perelman.tensor02CovDerivNormWith_rescaled_timeJet_error_le
    A T hq hQ hu hv b r x
end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem strongNeckBackground_zero_eq_round (δ : ℝ) :
    strongNeckBackgroundMetric δ 0 = DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x V W
  rw [strongNeckBackgroundMetric_of_nonpos δ 0 le_rfl, DifferentialGeometry.Geometry.Neck.roundCylinderMetric_eq_geometry]
  have hS := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner 0 (by norm_num)
    x.1.1 x.1.2 V.1 W.1 V.2 W.2
  have hR := Geometry.Metric.roundCylinderMetric_inner x.1 V W
  change (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric 0 (by norm_num)).inner x.1 V W =
    Geometry.Metric.roundCylinderMetric.inner x.1 V W
  apply hS.trans
  apply Eq.trans _ hR.symm
  have hr := Geometry.roundMetric_inner (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    x.1.1 V.1 W.1
  simpa only [sub_zero, mul_one] using congrArg (fun t => 2 * t + V.2 * W.2) hr

theorem TerminalLimitMetric.strongNeck_timeJet_error_eq_restrict
    (L : G.TerminalLimitMetric)
    (B : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2)
    (hzero : ∀ t, B 0 t = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.extendedMetric t))
    (hderiv : ∀ q t, t ∈ Icc a s → ∀ y,
      HasDerivWithinAt (fun u => B q u y) (B (q + 1) t y) (Icc a s) t)
    {t eps δ : ℝ} {k : ℕ} {x : G.terminalRegularOpen}
    (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 t) (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hmap : ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (N.chart z).1 = nk.map z.1)
    (q : ℕ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) :
    (G.flow.scalar t x.1 * (G.flow.scalar t x.1)⁻¹ ^ q) •
        N.tensorPullback (B q (RicciFlow.parabolicTime t (G.flow.scalar t x.1) v)) -
        BackwardNeckMetric.cylinderJet δ q v =
      restrictOpen0S 2 (V := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (nk.comparison.jet q v) := by
  ext z w
  change (G.flow.scalar t x.1 * (G.flow.scalar t x.1)⁻¹ ^ q) *
      N.tensorPullback (B q (RicciFlow.parabolicTime t (G.flow.scalar t x.1) v)) z w -
      BackwardNeckMetric.cylinderJet δ q v z w = nk.comparison.jet q v z.1 w
  rw [N.tensorPullback_apply]
  exact (L.strongNeck_comparison_timeJet_eq B hzero hderiv nk N hfit hmap q hv z w).symm

theorem TerminalLimitMetric.strongNeck_timeJet_error_bound
    (L : G.TerminalLimitMetric)
    (B : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2)
    (hzero : ∀ t, B 0 t = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.extendedMetric t))
    (hderiv : ∀ q t, t ∈ Icc a s → ∀ y,
      HasDerivWithinAt (fun u => B q u y) (B (q + 1) t y) (Icc a s) t)
    {t eps δ : ℝ} {k : ℕ} {x : G.terminalRegularOpen}
    (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 t) (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hmap : ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (N.chart z).1 = nk.map z.1)
    (q r : ℕ) (horder : r + 2 * q ≤ ⌈eps⁻¹⌉₊)
    {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
    tensor02CovDerivNormWith r
      ((G.flow.scalar t x.1 * (G.flow.scalar t x.1)⁻¹ ^ q) •
        N.tensorPullback (B q (RicciFlow.parabolicTime t (G.flow.scalar t x.1) v)) -
        BackwardNeckMetric.cylinderJet δ q v)
      (strongNeckBackgroundMetric δ v) (strongNeckBackgroundMetric δ v) z ≤ eps := by
  have heq := L.strongNeck_timeJet_error_eq_restrict B hzero hderiv nk N hfit hmap q hv
  rw [heq]
  have hmodel : (nk.cylinder.metric v).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) =
      strongNeckBackgroundMetric δ v := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    have hC := nk.cylinder.inner_eq v hv.2 y.1 V W
    have hS := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner v (hv.2.trans_lt zero_lt_one)
      y.1.1 y.1.2 V.1 W.1 V.2 W.2
    have hmetric := strongNeckBackgroundMetric_of_nonpos δ v hv.2
    rw [hmetric]
    exact hC.trans hS.symm
  have hnorm := Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (nk.cylinder.metric v) (nk.cylinder.metric v) (nk.comparison.jet q v) r z
  rw [hmodel] at hnorm
  apply hnorm.trans_le
  exact nk.comparison.close r q horder v hv z.1
    ⟨mem_univ _, by have := z.2.1; linarith, z.2.2.trans_le hfit⟩

private theorem abs_clip_sub_le {u v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) :
    |max (-1) (min u 0) - v| ≤ |u - v| := by
  by_cases hl : u ≤ -1
  · rw [min_eq_left (by linarith), max_eq_left hl,
      abs_of_nonpos (by linarith [hv.1] : -1 - v ≤ 0)]
    have hh := neg_le_abs (u - v)
    linarith
  · by_cases hu : 0 ≤ u
    · rw [min_eq_right hu, max_eq_right (by norm_num), zero_sub, abs_neg,
        abs_of_nonpos hv.2]
      have hh := le_abs_self (u - v)
      linarith
    · rw [min_eq_left (le_of_not_ge hu), max_eq_right (le_of_not_ge hl)]

theorem TerminalLimitMetric.exists_historical_neck_error_bound
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : δ < 1 / 4) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (nk : ∀ n, StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 (τ n))
    (N : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (hcenter : ∀ n, (N n).center = x)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hmap : ∀ n, ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, ((N n).chart z).1 = (nk n).map z.1)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ, (N n).chart z ∈ K)
    (hbudget : 2 * Real.sqrt ((3 : ℝ) ^ (k + 2)) * eps < δ) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2,
      (∀ t, B 0 t = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.extendedMetric t)) ∧
      (∀ q t, t ∈ Icc a s → ∀ y,
        B q t y = iteratedDerivWithin q
          (fun u => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.extendedMetric u) y) (Icc a s) t ∧
        HasDerivWithinAt (fun u => B q u y) (B (q + 1) t y) (Icc a s) t) ∧
      ∃ η : ℝ, η < δ ∧ ∀ᶠ n in atTop, ∀ r q : ℕ, r + 2 * q ≤ k →
        ∀ v ∈ Icc (-1 : ℝ) 0, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
          tensor02CovDerivNormWith r
            ((metricScalarAt L.metric x * (metricScalarAt L.metric x)⁻¹ ^ q) •
              (N n).tensorPullback (B q (s + v / metricScalarAt L.metric x)) -
              BackwardNeckMetric.cylinderJet δ q v)
            (strongNeckBackgroundMetric δ v) (strongNeckBackgroundMetric δ v) z ≤ η := by
  classical
  obtain ⟨B, hzero, hB, hconv⟩ :=
    L.exists_time_fields_clipped_neck_pullback_convergence_of_strongNecks
      hτ x hx nk hδ k N hcenter hK hcapture
  let Q := metricScalarAt L.metric x
  let qn := fun n => G.flow.scalar (τ n) x.1
  have hqn : ∀ n, 0 < qn n := fun n => (nk n).Q_pos
  have hlim : Tendsto qn atTop (𝓝 Q) := (L.tendsto_metricScalarAt x).comp hτ
  have hτ' := hτ.mono_right nhdsWithin_le_nhds
  let F := Real.sqrt ((3 : ℝ) ^ (k + 2))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hbudgetF : 2 * F * eps < δ := hbudget
  let η := (δ + 2 * F * eps) / 2
  let ζ := η - 2 * F * eps
  have hζ : 0 < ζ := by dsimp only [ζ, η]; linarith only [hbudgetF]
  have hη : η < δ := by dsimp only [η]; linarith only [hbudgetF]
  refine ⟨B, hzero, hB, η, hη, ?_⟩
  let E := fun n => |qn n / Q - 1| + |qn n| * |s - τ n|
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_one] using Real.tendsto_rescale_time_error_bound hlim hτ' hx.ne' 1
  have hratio : Tendsto (fun n => Q / qn n) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := Q)).div hlim hx.ne'
    change Tendsto (fun n => Q / qn n) atTop (𝓝 (Q / Q)) at ht
    have hQne : Q ≠ 0 := hx.ne'
    rw [div_self hQne] at ht
    exact ht
  have hmodel : ∀ᶠ n in atTop,
      (|Q / qn n - 1| + 2 * E n) * (3 * Real.sqrt 3) < ζ / 4 := by
    have ht := ((hratio.sub_const 1).abs.add (hE.const_mul 2)).mul_const (3 * Real.sqrt 3)
    have ht0 : Tendsto (fun n => (|Q / qn n - 1| + 2 * E n) * (3 * Real.sqrt 3))
        atTop (𝓝 0) := by simpa only [sub_self, abs_zero, mul_zero, add_zero, zero_mul] using ht
    exact ht0.eventually_lt_const (div_pos hζ (by norm_num))
  have hfinite (q : Fin (k + 1)) : ∀ᶠ n in atTop, ∀ r : ℕ, r + 2 * q ≤ k →
      ∀ v ∈ Icc (-1 : ℝ) 0, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        tensor02CovDerivNormWith r
          ((Q * Q⁻¹ ^ (q : ℕ)) • (N n).tensorPullback (B q (s + v / Q)) -
            BackwardNeckMetric.cylinderJet δ q v)
          (strongNeckBackgroundMetric δ v) (strongNeckBackgroundMetric δ v) z ≤ η := by
    let e := |Q * Q⁻¹ ^ (q : ℕ)|
    let α := ζ / (4 * (e + 1) * (F + 1))
    have he : 0 ≤ e := abs_nonneg _
    have he1 : 0 < e + 1 := add_pos_of_nonneg_of_pos he zero_lt_one
    have hF1 : 0 < F + 1 := add_pos_of_nonneg_of_pos hF zero_lt_one
    have hden : 0 < 4 * (e + 1) * (F + 1) :=
      mul_pos (mul_pos (by norm_num) he1) hF1
    have hα : 0 < α := div_pos hζ hden
    have hweights : ∀ᶠ n in atTop, |(Q / qn n) * (Q / qn n)⁻¹ ^ (q : ℕ)| ≤ 2 := by
      have ht := (hratio.mul ((hratio.inv₀ one_ne_zero).pow (q : ℕ))).abs
      have ht1 : Tendsto (fun n => |(Q / qn n) * (Q / qn n)⁻¹ ^ (q : ℕ)|)
          atTop (𝓝 1) := by simpa only [inv_one, one_pow, one_mul, abs_one] using ht
      exact (ht1.eventually_lt_const (by norm_num : (1 : ℝ) < 2)).mono fun _ h => h.le
    filter_upwards [hconv q α hα, hweights, hmodel] with n hn hw hm
    intro r hr v hv z hz
    let u := max (-1 : ℝ) (min (qn n * (s + v / Q - τ n)) 0)
    have hu : u ∈ Icc (-1 : ℝ) 0 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    let A := (N n).tensorPullback (B q (RicciFlow.parabolicTime (τ n) (qn n) u))
    let T := (N n).tensorPullback (B q (s + v / Q))
    have hsource := L.strongNeck_timeJet_error_bound B hzero
      (fun q t ht y => (hB q t ht y).2) (nk n) (N n) hfit (hmap n)
      q r (hr.trans hk) hu z
    have hclip : tensor02CovDerivNormWith r (T - A)
        (strongNeckBackgroundMetric δ 0) (strongNeckBackgroundMetric δ 0) z < α := by
      have hh := hn v hv r (by omega) z hz
      have heq : T - A = -((N n).tensorPullback
          (B q (Real.clippedAffineTime s (τ n) (qn n) Q v) - B q (s + v / Q))) := by
        rw [(N n).tensorPullback_sub]
        change T - A = -(A - T)
        exact (neg_sub A T).symm
      rw [heq]
      have hneg : tensor02CovDerivNormWith r
          (-((N n).tensorPullback
            (B q (Real.clippedAffineTime s (τ n) (qn n) Q v) - B q (s + v / Q))))
          (strongNeckBackgroundMetric δ 0) (strongNeckBackgroundMetric δ 0) z =
          tensor02CovDerivNormWith r
            ((N n).tensorPullback
              (B q (Real.clippedAffineTime s (τ n) (qn n) Q v) - B q (s + v / Q)))
            (strongNeckBackgroundMetric δ 0) (strongNeckBackgroundMetric δ 0) z := by
        let g0 : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
          strongNeckBackgroundMetric δ 0
        have hs := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul g0 g0 (-1 : ℝ)
          ((N n).tensorPullback
            (B q (Real.clippedAffineTime s (τ n) (qn n) Q v) - B q (s + v / Q))) r z
        simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hs
      rw [hneg, strongNeckBackground_zero_eq_round]
      exact hh
    have huv : |u - v| ≤ E n := by
      have hb := Real.abs_rescale_time_sub_le (q := qn n) (Q := Q) (s := s) (τ := τ n)
        (show |v| ≤ 1 from abs_le.mpr ⟨hv.1, hv.2.trans (by norm_num)⟩)
      exact (abs_clip_sub_le hv).trans (by simpa only [mul_one] using hb)
    have hfac : Real.sqrt ((3 : ℝ) ^ (r + 2)) ≤ F :=
      Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by omega))
    have herror : tensor02CovDerivNormWith r
        ((Q * Q⁻¹ ^ (q : ℕ)) • T - RicciFlow.Surgery.Topology.cylinderReferenceJet δ (q : ℕ) v)
        (strongNeckBackgroundMetric δ v) (strongNeckBackgroundMetric δ v) z ≤
        |(Q / qn n) * (Q / qn n)⁻¹ ^ (q : ℕ)| * Real.sqrt ((3 : ℝ) ^ (r + 2)) *
          tensor02CovDerivNormWith r
            ((qn n * (qn n)⁻¹ ^ (q : ℕ)) • A - RicciFlow.Surgery.Topology.cylinderReferenceJet δ (q : ℕ) u)
            (strongNeckBackgroundMetric δ u) (strongNeckBackgroundMetric δ u) z +
        |Q * Q⁻¹ ^ (q : ℕ)| * Real.sqrt ((3 : ℝ) ^ (r + 2)) *
          tensor02CovDerivNormWith r (T - A)
            (strongNeckBackgroundMetric δ 0) (strongNeckBackgroundMetric δ 0) z +
        (|Q / qn n - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) := by
      exact DifferentialGeometry.RicciFlow.Perelman.tensor02CovDerivNormWith_rescaled_timeJet_error_le
        A T (hqn n) hx hu hv (q : ℕ) r z
    have hs : |Q / qn n * (Q / qn n)⁻¹ ^ (q : ℕ)| *
        Real.sqrt ((3 : ℝ) ^ (r + 2)) *
        tensor02CovDerivNormWith r ((qn n * (qn n)⁻¹ ^ (q : ℕ)) • A - BackwardNeckMetric.cylinderJet δ q u)
          (strongNeckBackgroundMetric δ u) (strongNeckBackgroundMetric δ u) z ≤
        2 * F * eps :=
      mul_le_mul (mul_le_mul hw hfac (Real.sqrt_nonneg _) (by norm_num)) hsource
        (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hF)
    have ht : e * Real.sqrt ((3 : ℝ) ^ (r + 2)) *
        tensor02CovDerivNormWith r (T - A)
          (strongNeckBackgroundMetric δ 0) (strongNeckBackgroundMetric δ 0) z ≤ ζ / 4 := by
      have hprod := mul_le_mul
        (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)) hclip.le
        (Real.sqrt_nonneg _) (mul_nonneg he hF)
      have hsmall : e * F * α ≤ ζ / 4 := by
        dsimp only [α]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hden).mpr
        nlinarith only [hζ, mul_nonneg hζ.le he, mul_nonneg hζ.le hF]
      exact hprod.trans hsmall
    have hm' : (|Q / qn n - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) < ζ / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith only [huv]) (by positivity)).trans_lt hm
    apply herror.trans
    change _ ≤ η
    calc
      _ ≤ 2 * F * eps + ζ / 4 + ζ / 4 := add_le_add (add_le_add hs ht) hm'.le
      _ ≤ η := by dsimp only [ζ]; linarith only [hζ]
  have hall := eventually_all.mpr hfinite
  filter_upwards [hall] with n hn
  intro r q hr
  exact hn ⟨q, by omega⟩ r hr

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
