module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ParabolicScaling
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (ancientTimeInterval)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
local instance instTopologicalSpacePoleRescaledReducedLength : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleRescaledReducedLength : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleRescaledReducedLength : IsManifold I ∞ F.M := F.smooth

theorem poleRescaledFlowSeq_redLength_one
    (hcar : ancientTimeInterval.carrier = Iic 0) (hreg : ancientTimeInterval.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    (i : ℕ) (p x : F.M) :
    redLength ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p x 1 =
      redLength F.S b p x (tau i + b) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  change redLength (parabolicSolution F.S b (tau i + b)⁻¹ (inv_pos.mpr (hsigma i)) hbmem)
    0 p x 1 = _
  have h := redLength_parabolic F.S b (tau i + b)⁻¹ b (tau i + b)
    (inv_pos.mpr (hsigma i)) hbmem (hsigma i).le p x
  simpa only [parabolicBackward, sub_self, mul_zero, inv_mul_cancel₀ (hsigma i).ne'] using h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
