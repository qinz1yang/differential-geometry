module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Seam
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorLocalFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalClosedSolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section

open Set Filter Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private local instance : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 E.incoming.terminalRegularOpen :=
  IsManifold.of_le (n := ∞) (by decide)

local instance instIsManifoldSurvivorMetricSeam (W : TopologicalSpace.Opens E.incoming.terminalRegularOpen) :
    IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 W := IsManifold.of_le (n := ∞) (by decide)

theorem exists_survivor_solution_across_event
    (G : Q.IncomingSlab s b) (hmetric : G.flow.metric s = E.outputMetric)
    (W : TopologicalSpace.Opens E.incoming.terminalRegularOpen) (x₀ : W)
    (hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old))
    {c d : ℝ} (hac : a ≤ c) (hcs : c < s) (hsd : s < d) (hdb : d < b) :
    letI : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel W.isOpen)
    ∃ (F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          E.incoming.terminalRegularOpen Q.Carrier ∞)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W)),
      F.source = W ∧ IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen s b G.lt) ∧
      (∀ x ∈ W, E.RegularCrossing x.val (F x)) ∧
      S.metric s = E.terminal.metric.restrictOpen W ∧
      (∀ t (x : W) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        (S.metric t).inner x v w =
          (G.flow.metric t).inner (F x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F x w)) ∧
      IsSolutionOn (E.terminal.closedSolution W) (Analysis.TimeInterval.RealTimeInterval.closed _ _ hcs.le) ∧
      IsSolutionOn ({ metric := fun t =>
          if t ≤ s then (E.terminal.extendedMetric t).restrictOpen W else S.metric t } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W)) (Analysis.TimeInterval.RealTimeInterval.closed c d (hcs.trans hsd).le) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
        (fun q : ℝ × W =>
          (⟨q.2, ((if q.1 ≤ s then (E.terminal.extendedMetric q.1).restrictOpen W
            else S.metric q.1)).inner q.2⟩ :
            TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
              (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ]
                TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
        (Icc c d ×ˢ (univ : Set W)) ∧
      ∀ m : ℕ, ∀ x : W,
        iteratedDerivWithin m
          (fun t => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField
            ((E.terminal.extendedMetric t).restrictOpen W) x) (Icc c s) s =
        iteratedDerivWithin m
          (fun t => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (S.metric t) x) (Icc s d) s := by
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel W.isOpen)
  obtain ⟨F, S, hsource, hS, hcross, hstart, hpull⟩ :=
    E.exists_survivor_local_flow G hmetric W x₀ hW
  let gL := fun t => (E.terminal.extendedMetric t).restrictOpen W
  have hleft := E.terminal.extendedMetric_restrictOpen_jointContMDiffOn W hac hcs
  have hright := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    S.metric (Icc s d) (by
      have hFsmooth : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun x : W => F x.val) :=
        F.contMDiffOn.comp_contMDiff contMDiff_subtype_val (by
          intro x
          rw [hsource]
          exact x.property)
      intro p i j
      apply DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback G.flow.metric (Icc s d)
        (G.smoothUpTo.jointContMDiffOn.mono (fun q hq =>
          ⟨⟨hq.1.1, hq.1.2.trans_lt hdb⟩, hq.2⟩)) S.metric
        (fun x : W => F x.val) hFsmooth
      intro t ht x v w
      have hd := mfderiv_restrict_open (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : E.incoming.terminalRegularOpen → Q.Carrier) W x
      have hv := DFunLike.congr_fun hd v
      have hw := DFunLike.congr_fun hd w
      exact (hpull t x v w).trans
        (congrArg₂ (fun v w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => (G.flow.metric t).inner (F x) v w)
          hv.symm hw.symm))
  have hpdeL : ∀ t ∈ Ioo c s, ∀ x : W, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      HasDerivAt (fun u => (gL u).inner x v w) (-2 * ricciTensor (gL t) x v w) t := by
    intro t ht x v w
    exact E.terminal.extendedMetric_restrictOpen_hasDerivAt W
      ⟨hac.trans_lt ht.1, ht.2⟩ x v w
  have hpdeR : ∀ t ∈ Ioo s d, ∀ x : W, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      HasDerivAt (fun u => (S.metric u).inner x v w)
        (-2 * ricciTensor (S.metric t) x v w) t := by
    intro t ht x v w
    have hd := metricDerivAt S hS ⟨t, ⟨ht.1, ht.2.trans hdb⟩⟩ x v w
    have hr := metricRicciAt_apply_eq_ricciTensor (S.metric t) x v w
    dsimp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] at hd
    erw [hr] at hd
    exact hd
  have hmatch : gL s = S.metric s := by
    simpa only [gL, DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
      using hstart.symm
  exact ⟨F, S, hsource, hS, hcross, hstart, hpull,
    E.terminal.closedSolution_isSolutionOn W hac hcs,
    isSolutionOn_ite_of_ricciFlow gL S.metric hcs hsd hleft hright hpdeL hpdeR hmatch,
    metricCLMSection_jointContMDiffOn_ite_of_ricciFlow gL S.metric
      hcs hsd hleft hright hpdeL hpdeR hmatch,
    fun m x => metricTensorField_iteratedDerivWithin_eq_of_ricciFlow gL S.metric
      hcs hsd hleft hright hpdeL hpdeR hmatch m x⟩

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
