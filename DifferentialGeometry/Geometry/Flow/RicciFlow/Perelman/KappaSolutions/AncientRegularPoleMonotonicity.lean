module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Monotonicity
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution

open Filter Set
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions (intrinsicReducedVolume)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D}

local instance AncientRegularPoleMonotonicity.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientRegularPoleMonotonicity : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientRegularPoleMonotonicity : IsManifold I ∞ F.M := F.smooth
local instance AncientRegularPoleMonotonicity.instT2SpaceM : T2Space F.M := F.t2
local instance instSigmaCompactSpaceAncientRegularPoleMonotonicity : SigmaCompactSpace F.M := F.sigmaCompact

theorem reducedVolume_antitone_of_regular_base
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {T : ℝ} (hT : T ∈ D.regular) :
    AntitoneOn (intrinsicReducedVolume F.S T p) (Ioi 0) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _, x, hx⟩ := hF.notFlat
    exact ⟨finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) x (by decide : 0 < 4) (F.S.rm04 t x) hx⟩
  let _ : ConnectedSpace F.M := hF.connected
  have hTneg : T < 0 := by simpa only [hF.regular_eq, mem_Iio] using hT
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric T) :=
    ⟨hF.complete T (D.regular_subset hT)⟩
  obtain ⟨K, hK⟩ := hF.exists_rmNormSq_le
  intro tau₁ h₁ tau₂ _ h₁₂
  have hslab : Icc (T - tau₂) T ⊆ D.regular := by
    intro t ht
    simpa only [hF.regular_eq, mem_Iio] using ht.2.trans_lt hTneg
  exact DifferentialGeometry.RicciFlow.Perelman.redVolume_anti_of_rm
    (I := I) (D := D) F.S F.isSolution T hcomplete p
    (fun sigma _ hreg => ⟨K, fun t ht x => hK t (D.regular_subset (hreg ht)) x⟩)
    h₁ h₁₂ hslab

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution
