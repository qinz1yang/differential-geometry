module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.NhdsWithin

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u v uE uH

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type v} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private theorem comparisonMetric_time_contDiff
    {D : Analysis.TimeInterval.RealTimeInterval}
    (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hT : IsSolutionOn T D)
    (hcarrier : D.carrier = Iic (0 : ℝ)) (hregular : D.regular = Iio (0 : ℝ))
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (x : N) :
    ContDiffOn ℝ ∞ (fun t => metricTensorField (T.metric t) x) (Icc a b) := by
  classical
  have hslab : Icc (a - 1) b ⊆ D.carrier := by
    rw [hcarrier]
    exact fun _ ht => ht.2.trans hb
  have hreg : Ioo (a - 1) b ⊆ D.regular := by
    rw [hregular]
    exact fun _ ht => ht.2.trans_le hb
  obtain ⟨V, _hV, hxV, _hVt, hgram⟩ :=
    solution_chartGram_contDiffOn_closed T hT (a := a - 1) (c := a) (b := b)
      (by linarith) hab hslab hreg x
  have hx : x ∈ (trivializationAt E (TangentSpace J) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace J) x
  let basis := chartBasisFamily (I := J) x hx
  have hc (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞
        (fun t => DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := J) basis (metricTensorField (T.metric t) x) slots)
        (Icc a b) := by
    have hm := (hgram (slots 0) (slots 1)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hxV⟩)
    apply hm.congr
    intro t _ht
    change (T.metric t).inner x (basis (slots 0)) (basis (slots 1)) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := J) (T.metric t) x (slots 0) (slots 1) (extChartAt J x x)
    dsimp only [basis]
    rw [chartBasisFamily_apply, chartBasisFamily_apply]
    simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
      (extChartAt J x).left_inv (mem_extChartAt_source x)]
  have hsum : ContDiffOn ℝ ∞
      (fun t => ∑ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := J) basis (metricTensorField (T.metric t) x) slots •
        DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SBasis (I := J) basis 2 slots) (Icc a b) :=
    ContDiffOn.sum fun slots _ => (hc slots).smul_const _
  simpa only [← DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SBasis_repr, Module.Basis.sum_repr] using hsum

theorem metricComparison_hasDerivWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS : IsSolutionOn S D)
    (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hT : IsSolutionOn T D)
    (hcarrier : D.carrier = Iic (0 : ℝ)) (hregular : D.regular = Iio (0 : ℝ))
    {f : N → M} {K : Set N} {a b epsilon : ℝ} {order : ℕ}
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn T.metric S.metric f K (Icc a b) order epsilon)
    (hab : a < b) (hb : b ≤ 0)
    (q : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : N) (hx : x ∈ K)
    (v : Fin 2 → TangentSpace J x) :
    HasDerivWithinAt (fun s => C.jet q s x v) (C.jet (q + 1) t x v) (Icc a b) t := by
  let w : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f x) := fun j => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f x (v j)
  have hsource : ContDiffOn ℝ ∞
      (fun s => (S.metric s).inner (f x) (w 0) (w 1)) (Icc a b) := by
    have hh := (tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := f x) w).contDiff.comp_contDiffOn
      (comparisonMetric_time_contDiff S hS hcarrier hregular hab hb (f x))
    change ContDiffOn ℝ ∞ (fun s => metricTensorField (S.metric s) (f x) w)
      (Icc a b) at hh
    simpa only [metricTensorField_apply] using hh
  have hlimit : ContDiffOn ℝ ∞
      (fun s => (T.metric s).inner x (v 0) (v 1)) (Icc a b) := by
    have hh := (tensor0SEvalCLM (I := J) (x := x) v).contDiff.comp_contDiffOn
      (comparisonMetric_time_contDiff T hT hcarrier hregular hab hb x)
    change ContDiffOn ℝ ∞ (fun s => metricTensorField (T.metric s) x v)
      (Icc a b) at hh
    simpa only [metricTensorField_apply] using hh
  let g (r : ℕ) (s : ℝ) : ℝ := iteratedDerivWithin r
    (fun u => (S.metric u).inner (f x) (w 0) (w 1) -
      (T.metric u).inner x (v 0) (v 1)) (Icc a b) s
  have hg (r : ℕ) (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (g r) (g (r + 1) s) (Icc a b) s := by
    have hr : (r : WithTop ℕ∞) < ∞ :=
      WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top r)
    have hd := ((hsource.sub hlimit).differentiableOn_iteratedDerivWithin
      hr (uniqueDiffOn_Icc hab) s hs).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hd
    exact hd
  have hzero (s : ℝ) (_hs : s ∈ Icc a b) : C.jet 0 s x v = g 0 s := by
    rw [C.jet_zero, C.pullback_eq s x hx]
    simp only [g, iteratedDerivWithin_zero, w]
  have heq := DifferentialGeometry.Analysis.derivWithin_tower_eq_of_hasDerivWithinAt (uniqueDiffOn_Icc hab)
    (fun r s => C.jet r s x v) g (fun r s hs => C.jet_succ r s hs x hx v) hg hzero
  have hd := (hg q t ht).congr_deriv (heq (q + 1) t ht).symm
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun s hs => heq q s hs)) (heq q t ht)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
