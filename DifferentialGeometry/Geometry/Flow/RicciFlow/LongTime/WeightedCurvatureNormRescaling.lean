module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject.Defs
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

universe u

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature

universe u

private theorem rm_sq_eq_of_open_heq_CXSP {P : OrientedThreeStage.{u}}
    {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    (gU : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U) (gV : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V)
    (hg : HEq gU gV) (xU : U) (xV : V) (hx : HEq xU xV) :
    normSq0S gU xU 4 (metricRm04At gU xU) =
      normSq0S gV xV 4 (metricRm04At gV xV) := by
  subst hUV
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hx
  rfl

theorem TerminalLimitMetric.weighted_rm_sq_rescale
    {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) (c : ℝ) (hc : 0 < c) (r : ℝ)
    (xScaled : (G.rescale c hc).terminalRegularOpen) (x : G.terminalRegularOpen)
    (hx : HEq xScaled x) :
    (r / Real.sqrt c) ^ 4 * normSq0S (L.rescale c hc).metric xScaled 4
        (metricRm04At (L.rescale c hc).metric xScaled) =
      r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) := by
  have hnorm := rm_sq_eq_of_open_heq_CXSP (G.rescale_terminalRegularOpen c hc)
    (L.rescale c hc).metric (scaleMetric c⁻¹ (inv_pos.mpr hc) L.metric)
    (L.rescale_metric_heq c hc) xScaled x hx
  rw [hnorm]
  exact weighted_normSq0S_rm04_scaleMetric L.metric c hc r x

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
