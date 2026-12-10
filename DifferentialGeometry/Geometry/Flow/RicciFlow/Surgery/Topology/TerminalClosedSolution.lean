module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem TerminalLimitMetric.extendedMetric_restrictOpen_jointContMDiffOn
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {c : ℝ} (hac : a ≤ c) (hcs : c < s) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × W => (⟨q.2, ((L.extendedMetric q.1).restrictOpen W).inner q.2⟩ :
        TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (Icc c s ×ˢ univ) := by
  apply DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => (L.extendedMetric t).restrictOpen W) (Icc c s)
  intro p i j
  refine DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback L.extendedMetric (Icc c s)
    (L.extendedMetric_jointContMDiffOn hac hcs) (fun t => (L.extendedMetric t).restrictOpen W)
    Subtype.val contMDiff_subtype_val ?_ p i j
  intro t _ x v w
  simp only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]

theorem TerminalLimitMetric.extendedMetric_restrictOpen_hasDerivAt
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {t : ℝ} (ht : t ∈ Ioo a s) (x : W) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    HasDerivAt (fun u => ((L.extendedMetric u).restrictOpen W).inner x v w)
      (-2 * ricciTensor ((L.extendedMetric t).restrictOpen W) x v w) t := by
  have hd := L.extendedMetric_hasDerivAt ht x.val v w
  rw [Geometry.Curvature.ricciTensor_restrictOpen]
  simpa only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply] using hd

def TerminalLimitMetric.closedSolution
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
  : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W) :=
  { metric := fun t => (L.extendedMetric t).restrictOpen W }

@[simp] theorem TerminalLimitMetric.closedSolution_metric
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    (t : ℝ) :
    (L.closedSolution W).metric t = (L.extendedMetric t).restrictOpen W := rfl

theorem TerminalLimitMetric.closedSolution_before
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {t : ℝ} (ht : t < s) :
    (L.closedSolution W).metric t =
      ((G.flow.metric t).restrictOpen G.terminalRegularOpen).restrictOpen W := by
  rw [L.closedSolution_metric, L.extendedMetric_before ht]

theorem TerminalLimitMetric.closedSolution_terminal
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen) :
    (L.closedSolution W).metric s = L.metric.restrictOpen W := by
  rw [L.closedSolution_metric, L.extendedMetric_terminal]

theorem TerminalLimitMetric.closedSolution_isSolutionOn
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {c : ℝ} (hac : a ≤ c) (hcs : c < s) : RicciFlow.IsSolutionOn (L.closedSolution W) (Analysis.TimeInterval.RealTimeInterval.closed c s hcs.le) := by
  apply RicciFlow.isSolutionOn_of_joint_metric (Analysis.TimeInterval.RealTimeInterval.closed c s hcs.le)
    (uniqueDiffOn_Icc hcs) (fun t => (L.extendedMetric t).restrictOpen W)
    (L.extendedMetric_restrictOpen_jointContMDiffOn W hac hcs)
  intro t ht x v w
  exact (L.extendedMetric_restrictOpen_hasDerivAt W
    ⟨hac.trans_lt ht.1, ht.2⟩ x v w).hasDerivWithinAt

theorem TerminalLimitMetric.extendedMetric_restrictOpen_hasDerivWithinAt
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {c t : ℝ} (hac : a ≤ c) (hcs : c < s) (ht : t ∈ Icc c s)
    (x : W) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    HasDerivWithinAt (fun u => ((L.extendedMetric u).restrictOpen W).inner x v w)
      (-2 * ricciTensor ((L.extendedMetric t).restrictOpen W) x v w) (Icc c s) t := by
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact RicciFlow.metric_inner_hasDerivWithinAt_on_closed_interval (L.closedSolution W)
    (L.closedSolution_isSolutionOn W hac hcs) hcs Subset.rfl Subset.rfl ht x v w

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

end

noncomputable section

open Set Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.closedSolution_chartGram_spatial_fderiv_continuousOn
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {c : ℝ} (hac : a ≤ c) (hcs : c < s) (p : W) :
    ContinuousOn (fun z : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => fderiv ℝ
      (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => Family.Gram.chartGramOp (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        ((L.closedSolution W).family (Analysis.TimeInterval.RealTimeInterval.closed c s hcs.le)) p (z.1, y)) z.2)
      (Icc c s ×ˢ interior (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) := by
  exact (L.closedSolution W).chartGram_spatial_fderiv_continuousOn_of_joint_metric
    (Icc c s) (L.extendedMetric_restrictOpen_jointContMDiffOn W hac hcs) p

theorem TerminalLimitMetric.closedSolution_scalarOnE_spatial_fderiv_continuousOn
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {c : ℝ} (hac : a ≤ c) (hcs : c < s) (p : W) :
    ContinuousOn (fun z : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p
        ((L.closedSolution W).scalar z.1)) z.2)
      (Icc c s ×ˢ interior (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) := by
  exact (L.closedSolution W).scalarOnE_spatial_fderiv_continuousOn_of_joint_metric
    (Icc c s) (L.extendedMetric_restrictOpen_jointContMDiffOn W hac hcs) p

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

end
