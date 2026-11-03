module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
public import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem edist_restrict_eq_center
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (U : Opens M)
    (x y : U) {ρ : ℝ} (hball : riemannianBallOf g x.val ρ ⊆ U)
    (hy : riemannianEDistOf g x.val y.val < ENNReal.ofReal ρ) :
    riemannianEDistOf (g.restrictOpen U) x y = riemannianEDistOf g x.val y.val := by
  exact riemannianEDistOf_restrictOpen_eq_of_mem_ball g U x y hball hy

theorem terminal_edist_le_output_of_survivor_ball
    (H : ObservedHistory.{u}) (i : Fin H.eventCount) {ρ : ℝ}
    (x y : H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le)
    (hball : riemannianBallOf (H.initialMetric i.succ) x.val ρ ⊆
      H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le)
    (hy : riemannianEDistOf (H.initialMetric i.succ) x.val y.val < ENNReal.ofReal ρ) :
    riemannianEDistOf (H.event i).terminal.metric
        (H.backwardSurvivorTerminalMap i.castSucc i.succ i.castSucc_lt_succ.le
          i le_rfl le_rfl x)
        (H.backwardSurvivorTerminalMap i.castSucc i.succ i.castSucc_lt_succ.le
          i le_rfl le_rfl y) ≤
      riemannianEDistOf (H.initialMetric i.succ) x.val y.val := by
  let U := H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le
  let f := H.backwardSurvivorTerminalMap i.castSucc i.succ i.castSucc_lt_succ.le
    i le_rfl le_rfl
  have hf := H.backwardSurvivorTerminalMap_isLocalDiffeomorph i.castSucc i.succ
    i.castSucc_lt_succ.le i le_rfl le_rfl
  have hm : H.backwardSurvivorMap i.castSucc i.succ i.castSucc_lt_succ.le
      i.succ i.castSucc_lt_succ.le le_rfl = Subtype.val :=
    funext (H.backwardSurvivorMap_last i.castSucc i.succ i.castSucc_lt_succ.le)
  have hinner (z : U) (v : TangentSpace ThreeModel z) :
      (H.event i).terminal.metric.inner (f z)
        (mfderiv ThreeModel ThreeModel f z v) (mfderiv ThreeModel ThreeModel f z v) =
      ((H.initialMetric i.succ).restrictOpen U).inner z v v := by
    have hh := H.backwardSurvivorMap_metric_crossing i.castSucc i.succ
      i.castSucc_lt_succ.le i le_rfl le_rfl z v v
    rw [hm, mfderiv_subtype_val_apply] at hh
    exact hh.symm
  have hh := edistOf_le_of_quad_of_localDiffeomorph
    ((H.initialMetric i.succ).restrictOpen U) (H.event i).terminal.metric f hf
    (c := 1) one_pos (fun z v => by rw [hinner, one_mul]) x y
  simp only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at hh
  exact hh.trans_eq (edist_restrict_eq_center _ U x y hball hy)

end DifferentialGeometry.RicciFlow.LongTime
