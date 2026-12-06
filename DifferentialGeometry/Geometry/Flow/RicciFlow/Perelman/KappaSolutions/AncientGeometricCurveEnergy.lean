module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalEnergy
public import DifferentialGeometry.Geometry.Metric.Comparison.GeometricCurveEnergy
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance AncientGeometricCurveEnergy.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance AncientGeometricCurveEnergy.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientGeometricCurveEnergy : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_ancientKappa_riemannianEDist_sq_div_le_action
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    {L c : ℝ} (hL : 0 < L) (n : ℕ) (hc : L * (4 : ℝ) ^ n ≤ c) :
    ∃ j ≤ n,
      (riemannianEDistOf (F.S.base.metric 0) (alpha 0)
        (alpha (L * (4 : ℝ) ^ j))).toReal ^ 2 / (L * (4 : ℝ) ^ j) ≤
        8 * lRegularizedAction F.S 0 alpha 0 c / (n + 1 : ℝ) := by
  obtain ⟨j, hj, hsmall⟩ := exists_riemannianEDistOf_sq_div_le_curveEnergy
    (F.S.base.metric 0) alpha halpha hL n
  have hlast : 0 ≤ L * (4 : ℝ) ^ n := mul_nonneg hL.le (pow_nonneg (by norm_num) n)
  have henergy : curveEnergy (F.S.base.metric 0) alpha 0 (L * (4 : ℝ) ^ n) ≤
      2 * lRegularizedAction F.S 0 alpha 0 c := by
    have hInt := integrableOn_inner_mfderiv_self_of_contMDiffOn
      (F.S.base.metric 0) (a := 0) (b := c) halpha.contMDiffOn
    exact (curveEnergy_mono (F.S.base.metric 0) le_rfl hlast hc hInt).trans
      (curveEnergy_terminal_le_two_mul_action_of_ancient F hF alpha halpha (hlast.trans hc))
  refine ⟨j, hj, hsmall.trans ?_⟩
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 4))
    (by positivity : 0 ≤ (n + 1 : ℝ))
  convert h using 1
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
