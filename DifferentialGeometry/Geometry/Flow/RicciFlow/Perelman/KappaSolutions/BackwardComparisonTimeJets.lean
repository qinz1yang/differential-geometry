module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardForwardNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ComparisonTimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private local instance backwardComparisonC1
    (F : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) ancientTimeInterval) : IsManifold ThreeSpaceModel 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance backwardComparisonSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

local instance backwardComparisonBufferSigma (epsilon : ℝ) :
    SigmaCompactSpace (spatialNeckBuffer epsilon) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen SpatialNeckCylinderModel (spatialNeckBuffer epsilon).isOpen)

private theorem ancientMetricTensor_contDiffOn
    (F : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) ancientTimeInterval)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (x : F.M) :
    ContDiffOn ℝ ∞ (fun t => metricTensorField (F.S.base.metric t) x) (Icc a b) := by
  classical
  have hslab : Icc (a - 1) b ⊆ ancientTimeInterval.carrier := fun _ ht => ht.2.trans hb
  have hreg : Ioo (a - 1) b ⊆ ancientTimeInterval.regular := fun _ ht => ht.2.trans_le hb
  obtain ⟨V, _hV, hxV, _hVt, hgram⟩ :=
    solution_chartGram_contDiffOn_closed F.S F.isSolution (a := a - 1) (c := a) (b := b)
      (by linarith) hab hslab hreg x
  have hx : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeSpaceModel) x).baseSet :=
    mem_baseSet_trivializationAt ThreeSpace (TangentSpace ThreeSpaceModel) x
  let basis := DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := ThreeSpaceModel) x hx
  have hc (slots : Fin 2 → Fin (Module.finrank ℝ ThreeSpace)) :
      ContDiffOn ℝ ∞
        (fun t => component0S (I := ThreeSpaceModel) basis (metricTensorField (F.S.base.metric t) x) slots)
        (Icc a b) := by
    have hm := (hgram (slots 0) (slots 1)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hxV⟩)
    apply hm.congr
    intro t _ht
    change (F.S.base.metric t).inner x (basis (slots 0)) (basis (slots 1)) =
      chartGramOnE (I := ThreeSpaceModel) (F.S.base.metric t) x (slots 0) (slots 1) (extChartAt ThreeSpaceModel x x)
    dsimp only [basis]
    rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
    simp only [chartGramOnE, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      (extChartAt ThreeSpaceModel x).left_inv (mem_extChartAt_source x)]
  have hsum : ContDiffOn ℝ ∞
      (fun t => ∑ slots, component0S (I := ThreeSpaceModel) basis (metricTensorField (F.S.base.metric t) x) slots •
        tensor0SBasis (I := ThreeSpaceModel) basis 2 slots) (Icc a b) :=
    ContDiffOn.sum fun slots _ => (hc slots).smul_const _
  simpa only [← tensor0SBasis_repr, Module.Basis.sum_repr] using hsum

theorem backwardMetricComparison_hasDerivWithinAt
    (F : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) ancientTimeInterval)
    (tau : ℝ) (htau : 0 < tau) (epsilon : ℝ)
    {f : spatialNeckBuffer epsilon → F.M} {order : ℕ} {eta : ℝ}
    (C : MetricComparisonOn
      (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
      (backwardScaledMetric F.S tau htau) f univ (Icc (1 : ℝ) 3) order eta)
    (q : ℕ) (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3)
    (x : spatialNeckBuffer epsilon) (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun r => C.jet q r x v) (C.jet (q + 1) theta x v)
      (Icc (1 : ℝ) 3) theta := by
  let w : Fin 2 → TangentSpace ThreeSpaceModel (f x) :=
    fun j => mfderiv SpatialNeckCylinderModel ThreeSpaceModel f x (v j)
  have hsource0 : ContDiffOn ℝ ∞
      (fun t => (F.S.base.metric t).inner (f x) (w 0) (w 1)) (Icc (-3 * tau) (-tau)) := by
    have hh : ContDiffOn ℝ ∞
        (fun t => metricTensorField (F.S.base.metric t) (f x) w)
        (Icc (-3 * tau) (-tau)) :=
      (tensor0SEvalCLM (I := ThreeSpaceModel) (x := f x) w).contDiff.comp_contDiffOn
        (ancientMetricTensor_contDiffOn F (by linarith : -3 * tau < -tau)
          (neg_nonpos.mpr htau.le) (f x))
    simpa only [metricTensorField_apply] using hh
  have hmap : MapsTo (fun t : ℝ => -tau * t) (Icc (1 : ℝ) 3) (Icc (-3 * tau) (-tau)) := by
    intro t ht
    constructor
    · simpa only [neg_mul, mul_neg, mul_comm] using
        mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr htau.le)
    · simpa only [mul_one] using
        mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr htau.le)
  have hsource : ContDiffOn ℝ ∞
      (fun t => (backwardScaledMetric F.S tau htau t).inner (f x) (w 0) (w 1))
      (Icc (1 : ℝ) 3) := by
    simp only [backwardScaledMetric, scaleMetric_inner]
    exact contDiffOn_const.mul (hsource0.comp (contDiffOn_const.mul contDiffOn_id) hmap)
  let horizontal := (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
    (x : SpatialNeckCylinder).1 (v 0).1 (v 1).1
  let axial := (v 0).2 * (v 1).2
  have hlimit : ContDiffOn ℝ ∞
      (fun t => (strongNeckBackgroundMetric epsilon (1 - t)).inner x (v 0) (v 1))
      (Icc (1 : ℝ) 3) := by
    have hlinear : ContDiffOn ℝ ∞ (fun t : ℝ => 2 * t * horizontal + axial) (Icc (1 : ℝ) 3) :=
      ((contDiffOn_const.mul contDiffOn_id).mul contDiffOn_const).add contDiffOn_const
    apply hlinear.congr
    intro t ht
    rw [strongNeckBackgroundMetric_of_nonpos epsilon (1 - t) (sub_nonpos.mpr ht.1),
      SmoothRiemannianMetric.restrictOpen_inner]
    erw [scalarOneShrinkingCylinderMetric_inner]
    dsimp only [horizontal, axial]
    ring
  have hregular : ContDiffOn ℝ ∞
      (fun r => (backwardScaledMetric F.S tau htau r).inner (f x) (w 0) (w 1) -
        (strongNeckBackgroundMetric epsilon (1 - r)).inner x (v 0) (v 1))
      (Icc (1 : ℝ) 3) := hsource.sub hlimit
  let g (b : ℕ) (t : ℝ) := iteratedDerivWithin b
    (fun r => (backwardScaledMetric F.S tau htau r).inner (f x) (w 0) (w 1) -
      (strongNeckBackgroundMetric epsilon (1 - r)).inner x (v 0) (v 1)) (Icc (1 : ℝ) 3) t
  have htimes : UniqueDiffOn ℝ (Icc (1 : ℝ) 3) := uniqueDiffOn_Icc (by norm_num)
  have hg (b : ℕ) (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 3) :
      HasDerivWithinAt (g b) (g (b + 1) t) (Icc (1 : ℝ) 3) t := by
    have hb : (b : WithTop ℕ∞) < ∞ :=
      WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top b)
    have hd := (hregular.differentiableOn_iteratedDerivWithin hb htimes t ht).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hd
    exact hd
  have hzero (t : ℝ) (_ht : t ∈ Icc (1 : ℝ) 3) : C.jet 0 t x v = g 0 t := by
    rw [C.jet_zero, C.pullback_eq t x (mem_univ x)]
    simp only [g, iteratedDerivWithin_zero, w]
  have heq : ∀ b t, t ∈ Icc (1 : ℝ) 3 → C.jet b t x v = g b t :=
    derivWithin_tower_eq_of_genuine htimes
    (fun b t => C.jet b t x v) g (fun b t ht => C.jet_succ b t ht x (mem_univ x) v) hg hzero
  have hd : HasDerivWithinAt (g q) (C.jet (q + 1) theta x v) (Icc (1 : ℝ) 3) theta :=
    (hg q theta htheta).congr_deriv (heq (q + 1) theta htheta).symm
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun t ht => heq q t ht))
    (heq q theta htheta)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
