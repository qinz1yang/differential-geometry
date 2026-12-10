module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientNonflatness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceMass.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Rigidity.Scalar
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.CompleteLattice.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance AsymptoticReducedVolumeStrictBound.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance AsymptoticReducedVolumeStrictBound.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance AsymptoticReducedVolumeStrictBound.instIsManifoldM : IsManifold I ∞ F.M := F.smooth
local instance AsymptoticReducedVolumeStrictBound.instT2SpaceM : T2Space F.M := F.t2
local instance AsymptoticReducedVolumeStrictBound.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact

theorem asymptoticReducedVolume_lt_one_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {b : ℝ} (hb : b < 0) :
    asymptoticReducedVolume F.S b p < 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨t, htb, ht, y, hy⟩ := hF.exists_rmNormSq_ne_zero_before b
  have hsqrt : 0 < Real.sqrt (F.rmNormSq (I := I) t y) := by
    apply Real.sqrt_pos.2
    exact lt_of_le_of_ne
      (by
        simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
          normSq0S_nonneg (I := I) (F.S.metric t) y 4 (F.S.rm04 t y))
      (Ne.symm hy)
  have hscalar : 0 < F.S.scalar t y := by
    have hbound := hF.rmNorm_le_scalar t ht y
    by_contra h
    have hnonpos : (Module.finrank ℝ E : ℝ) ^ 2 * F.S.scalar t y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt h)
    exact (not_lt_of_ge (hbound.trans hnonpos)) hsqrt
  let s : ℝ := b - t
  have hs : 0 < s := sub_pos.mpr htb
  have htime : b - s = t := by
    dsimp only [s]
    ring
  have hbmem : b ∈ D.carrier := by
    simpa only [hF.carrier_eq, mem_Iic] using hb.le
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric b) :=
    ⟨hF.complete b hbmem⟩
  have hslab : Icc (b - 2 * s) b ⊆ D.regular := by
    intro u hu
    simpa only [hF.regular_eq, mem_Iio] using hu.2.trans_lt hb
  obtain ⟨K, hK⟩ := hF.exists_rmNormSq_le
  have hstrict : intrinsicReducedVolume F.S b p (2 * s) < 1 := by
    change redVolume F.S b p (2 * s) < 1
    apply redVolume_lt_one_of_scalar_ne_zero F.S F.isSolution b hcomplete p
      (fun _ _ hreg => ⟨K, fun u hu z => hK u (D.regular_subset (hreg hu)) z⟩)
      hs (by linarith only [hs]) hslab y
    rw [htime]
    exact hscalar.ne'
  have hinf : asymptoticReducedVolume F.S b p ≤
      intrinsicReducedVolume F.S b p (2 * s) :=
    iInf_le (fun tau : Ioi (0 : ℝ) => intrinsicReducedVolume F.S b p tau)
      ⟨2 * s, mul_pos (by norm_num) hs⟩
  exact hinf.trans_lt hstrict

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
